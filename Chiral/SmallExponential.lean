module

public import Chiral.DuoFilter

/-!
# Uniform first-order expansion of small anti-Hermitian increments
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}
variable {G : Terms d} {g : ℝ}
variable {N : ℕ → ℕ} {U V : ℕ → Items d}

open NormedSpace Continuation
variable {X : Obs L}

theorem exp_error (h : star X = -X) :
    ‖exp X - 1 - X‖ ≤ ‖X‖^2 := by
  let f (t : ℝ) := exp (t • X) - t • X
  let f' (t : ℝ) := (exp (t • X) - 1) * X
  have hd (t) : HasDerivAt f (f' t) t := by
    have hh := (hasDerivAt_exp_smul_const X t).sub ((hasDerivAt_id' t).smul_const X)
    unfold f'
    rw [sub_mul,one_mul]
    rw [one_smul] at hh
    exact hh
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖f' t‖ ≤ ‖X‖^2 := by
    have hs : star (t • X) = -(t • X) := by rw [star_smul,star_trivial t,h,smul_neg]
    apply (norm_mul_le _ _).trans
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (exponential_le hs).trans
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := ‖X‖^2) (fun t _ => (hd t).hasDerivWithinAt) hb
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f,sub_right_comm (exp X) X (1:Obs L)] using hh

def boost (N : ℕ → ℕ) (A : Items d) : Items d := fun n z => (N n:ℝ) • A n z

def jump (A : Items d) : Items d := fun n z => exp (A n z) - 1

theorem jump_le (hs : ∀ n z, star (A n z) = -A n z)
    (hb : ∀ n z, ‖boost N A n z‖ ≤ b) (n z) : ‖boost N (jump A) n z‖ ≤ b := by
  have hh := hb n z
  rw [boost,norm_smul] at hh ⊢
  exact (mul_le_mul_of_nonneg_left (exponential_le (hs n z)) (norm_nonneg _)).trans hh

theorem jump_match (ha : Matches (boost N A))
    (hs : ∀ n z, star (A n z) = -A n z) (ht : Tendsto N atTop atTop) :
    Matches (boost N (jump A)) := by
  obtain ⟨b,hb,hu⟩ := ha.bound
  apply approximate ⟨b,hb,jump_le hs hu⟩
  intro ε he
  refine ⟨_,ha,?_⟩
  have hv : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [hv.eventually (eventually_gt_atTop 0),
    hv.eventually (eventually_ge_atTop (b^2/ε))] with n hn hk z
  have hh := hu n z
  rw [boost,norm_smul,Real.norm_of_nonneg hn.le] at hh
  rw [boost,boost,← smul_sub,norm_smul,Real.norm_of_nonneg hn.le,jump]
  apply (mul_le_mul_of_nonneg_left (exp_error (hs n z)) hn.le).trans
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,← sq,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hh _).trans ((div_le_iff₀ he).mp hk)

end SpinLimit
end Kitaev
