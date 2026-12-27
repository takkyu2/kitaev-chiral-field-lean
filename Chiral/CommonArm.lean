module

public import Chiral.BathPort

/-!
# Three edge directions in a common positive-energy basis
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

def armVector (a : Axis) (k : Cell L) := weightV (rebase a k)

theorem nonzero_base (a : Axis) (k : Cell L) : amplitude (rebase a k) ≠ 0 ↔ amplitude k ≠ 0 := by
  conv_lhs => rw [← norm_ne_zero_iff]
  conv_rhs => rw [← norm_ne_zero_iff]
  change rho (rebase a k) ≠ 0 ↔ rho k ≠ 0
  rw [rho_base]

theorem arm_sum (k : Cell L) : ∑ a, armVector a k = 3*(energyFrac k:ℂ) := by
  rw [show ∑ a, armVector a k = star (∑ a, unitPhase (rebase a k)) by rw [star_sum]; rfl,
    unit_sum,star_mul,star_ofNat]
  simp [mul_comm]

theorem arm_neg (a : Axis) (k : Cell L) : armVector a (-k) = star (armVector a k) := by
  rw [armVector,rebase_neg,weightV,unit_neg]
  rfl

theorem phase_base (a : Axis) (k : Cell L) :
    unitPhase (rebase a k) * wave (offset L a) k = unitPhase k := by
  rw [unitPhase,unitPhase,rho_base,amp_rebase,div_mul_eq_mul_div,mul_assoc,mul_comm (star _),
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm]
  simp

omit [DecidableEq d] in
theorem spin_base (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (k : Cell L) (b : Bool) :
    spinMode U f i a b (rebase a k) =
      if b then wave (offset L a) k • spinMode U f i 2 true k else spinMode U f i 2 false k := by
  have hs : spinMode U f i a b (rebase a k) = transform 2 (localLeg U f i a b) k := by
    simp only [spinMode,transform,coeff,rebase_invol a k,show rebase 2 k = k by rfl]
  rw [hs]
  cases b
  · rfl
  have he : localLeg U f i a true = fun p => localLeg U f i 2 true (p + offset L a) := by
    funext p
    have hn : site i a true p = site i 2 true (p+offset L a) := by
      simpa [site,move,shift,show offset L 2 = 0 by rfl] using site_neighbor i 2 a false p
    rw [localLeg,localLeg,hn]
  rw [he,transform_translate]
  rfl

omit [DecidableEq d] in
theorem create_base (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (k : Cell L) : create U f i a (rebase a k) = create U f i 2 k := by
  have he := not_iff_not.mp (nonzero_base a k)
  simp only [create,he,polarLeg,spin_base,Bool.false_eq_true,ite_false,ite_true,smul_smul,
    mul_assoc,phase_base]

omit [DecidableEq d] in
theorem common_arm (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis) :
    make (create U f i a) weightV = make (create U f i 2) (armVector a) := by
  rw [make,make,← Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol a))]
  change (L:ℂ)⁻¹ • ∑ k, weightV (rebase a k) • create U f i a (rebase a k) = _
  simp only [create_base,armVector]

end Bath

end Defect
end Kitaev
