module

public import Chiral.Twirl

/-!
# Propagation of commutators in a weighted supremum norm
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev


namespace Propagation
open Frequency Pauli
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a v t : ℝ}

theorem grow_pos {f f' : ℝ → E} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hi : ‖f 0‖ ≤ a) (hb : ∀ t, ‖f' t‖ ≤ v * ‖f t‖) (ht : 0 ≤ t) :
    ‖f t‖ ≤ a * Real.exp (v*t) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  rw [← gronwallBound_ε0]
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le (f' := f')
    (a := 0) (b := t) (K := v) (ε := 0) hc.continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) hi (fun x _ => by simpa using hb x) t ⟨ht,le_rfl⟩

theorem grow {f f' : ℝ → E} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hi : ‖f 0‖ ≤ a) (hb : ∀ t, ‖f' t‖ ≤ v * ‖f t‖) (t : ℝ) :
    ‖f t‖ ≤ a * Real.exp (v*|t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]; exact grow_pos hd hi hb ht
  have hn (u : ℝ) : HasDerivAt (fun z => f (-z)) (-(f' (-u))) u := by
    simpa only [Function.comp_def,neg_smul,one_smul] using
      (hd (-u)).scomp u (hasDerivAt_id' u).neg
  rw [abs_of_nonpos ht]
  simpa only [neg_neg] using grow_pos (v := v) hn (a := a) (by simpa using hi)
    (fun x => by rw [norm_neg]; exact hb _) (show 0 ≤ -t by exact neg_nonneg.mpr ht)

variable {d : Type} [Fintype d] [DecidableEq d] {A : Op d}

def back (A : Op d) (t : ℝ) := flow (Complex.I • A) t

theorem back_norm (ha : A.IsHermitian) (X V : Op d) (t : ℝ) :
    ‖bracket (back A t X) V‖ = ‖bracket X (evolve A t V)‖ := by
  let U := NormedSpace.exp (t • ((-Complex.I) • A))
  have hu : U ∈ unitary (Op d) := exp_unit (skew_time ha) t
  have hh : back A t X = dress U X := by
    rw [back,flow,dress,show star U = NormedSpace.exp (t • (Complex.I • A)) by
      simp only [U,NormedSpace.star_exp,star_smul,star_trivial t,show star A = A from ha,star_neg,
        Complex.star_def,Complex.conj_I,neg_neg]]
    simp only [U,neg_smul]
  rw [hh,evolve,flow_dress (skew_time ha),← norm_dress hu (bracket X _),bracket,
    bracket,dress_sub,dress_mul hu,dress_mul hu,dress_cancel hu]

theorem back_deriv (A X V : Op d) (t : ℝ) :
    HasDerivAt (fun u => bracket (back A u X) V)
      (Complex.I • bracket (back A t (bracket X A)) V) t := by
  have he := flow_deriv (Complex.I • A) X t
  have hv := (he.mul_const V).sub (he.const_mul V)
  convert hv using 1
  · rfl
  simp only [back,flow,bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub,mul_sub,sub_mul]

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {G : ι → Op d}

def RowBound (A : Op d) (G : ι → Op d) (w : ι → ℝ) (v : ℝ) : Prop :=
  ∀ (X : Op d) (a : ℝ), 0 ≤ a → (∀ j, w j * ‖bracket (G j) X‖ ≤ a) →
    ∀ i, w i * ‖bracket (bracket (G i) A) X‖ ≤ v * a

theorem propagate (ha : A.IsHermitian) (V : Op d) (hw : ∀ i, 0 ≤ w i)
    (hv : 0 ≤ v) (hr : RowBound A G w v) (ha' : 0 ≤ a)
    (hi : ∀ i, w i * ‖bracket (G i) V‖ ≤ a) (t : ℝ) (i : ι) :
    w i * ‖bracket (G i) (evolve A t V)‖ ≤ a * Real.exp (v*|t|) := by
  let f (t : ℝ) (j : ι) := w j • bracket (back A t (G j)) V
  let f' (t : ℝ) (j : ι) := w j • (Complex.I • bracket (back A t (bracket (G j) A)) V)
  have hf (t : ℝ) (j : ι) : ‖f t j‖ = w j * ‖bracket (G j) (evolve A t V)‖ := by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (hw _),back_norm ha]
  have hd (t) : HasDerivAt f (f' t) t := hasDerivAt_pi.mpr fun j =>
    (back_deriv A (G j) V t).const_smul (w j)
  have hb (t) : ‖f' t‖ ≤ v * ‖f t‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    unfold f'
    rw [norm_smul,Real.norm_of_nonneg (hw _),norm_smul,Complex.norm_I,one_mul,back_norm ha]
    exact hr _ _ (norm_nonneg _) (fun k => (hf t k).symm.trans_le (norm_le_pi_norm _ _)) j
  have h0 : ‖f 0‖ ≤ a := (pi_norm_le_iff_of_nonneg ha').mpr fun j => by
    rw [hf,evolve,flow_zero]; exact hi _
  rw [← hf]
  exact (norm_le_pi_norm _ _).trans (grow hd h0 hb t)

end Propagation
end Kitaev
