module

public import Chiral.ProbeBracket
public import Chiral.CommGrowth

/-!
# Local-in-time Gronwall and the derivative in a rotating frame
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

section Bound
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}

theorem grow_to_pos (hd : ∀ t, HasDerivAt f (f' t) t)
    (hi : ‖f 0‖ ≤ a) (ht : 0 ≤ t) (hb : ∀ u, |u| ≤ t → ‖f' u‖ ≤ v * ‖f u‖) :
    ‖f t‖ ≤ a * Real.exp (v*t) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  rw [← gronwallBound_ε0]
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le (f' := f')
    (a := 0) (b := t) (K := v) (ε := 0) hc.continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) hi (fun x hx => by
      simpa using hb x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)) t ⟨ht,le_rfl⟩

theorem grow_to (hd : ∀ t, HasDerivAt f (f' t) t)
    (hi : ‖f 0‖ ≤ a) (hb : ∀ u, |u| ≤ |t| → ‖f' u‖ ≤ v * ‖f u‖) :
    ‖f t‖ ≤ a * Real.exp (v*|t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at hb ⊢; exact grow_to_pos hd hi ht hb
  have hn (u : ℝ) : HasDerivAt (fun z => f (-z)) (-(f' (-u))) u := by
    simpa only [Function.comp_def,neg_smul,one_smul] using
      (hd (-u)).scomp u (hasDerivAt_id' u).neg
  rw [abs_of_nonpos ht] at hb ⊢
  simpa only [neg_neg] using grow_to_pos (v := v) hn (a := a) (by simpa using hi)
    (neg_nonneg.mpr ht) (fun x hx => by rw [norm_neg]; exact hb _ (by rwa [abs_neg]))
end Bound

variable {U G : ℝ → Obs L}
structure Motion (U G : ℝ → Obs L) : Prop where
  initial : U 0 = 1
  unit : ∀ t, U t ∈ unitary (Obs L)
  skew : ∀ t, star (G t) = -G t
  deriv : ∀ t, HasDerivAt U (U t * G t) t

theorem Motion.inward (h : Motion U G) (X : Obs L) (t : ℝ) :
    HasDerivAt (fun u => dress (star (U u)) X) (bracket (dress (star (U t)) X) (G t)) t := by
  have hd := h.deriv t
  simp only [dress,star_star]
  convert (hd.star.mul_const X).mul hd using 1
  rw [star_mul,h.skew,bracket]
  noncomm_ring

theorem Motion.outward (h : Motion U G) {f : ℝ → Obs L} (hd : HasDerivAt f Y t) :
    HasDerivAt (fun u => dress (U u) (f u)) (dress (U t) (Y - bracket (f t) (G t))) t := by
  have hu := h.deriv t
  convert (hu.mul hd).mul hu.star using 1 <;> try rfl
  rw [star_mul,h.skew,bracket,dress,Pi.mul_apply]
  noncomm_ring

theorem Motion.probe_deriv (h : Motion U G) (o : Cell L) (B : ℕ) (X : Obs L) (t : ℝ) :
    HasDerivAt (fun u => dress (U u) (probe o B (dress (star (U u)) X)))
      (dress (U t) (visible o B (G t) (dress (star (U t)) X))) t :=
  h.outward (((probe o B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h.inward X t))

end Scale
end Kitaev
