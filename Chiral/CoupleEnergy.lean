module

public import Chiral.SwitchEnergy

/-!
# Vacuum equation on the second copy and sector support after both rotations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {X Y R F P V : Op d} {B : Op n}

variable {Z : Op d} {t : ℝ}

omit [DecidableEq n] in
theorem plus_vacuum (hv : form U B * F = t • F) :
    form (gamma U) B * plus F = t • plus F := by
  rw [form_gamma,plus,fromBlocks_multiply,fromBlocks_smul]
  simp [hv]

omit [DecidableEq n] in
theorem coupled_vacuum (h : Legs U) (hv : form U B * F = t • F) (Y : Op d) :
    raised (copyD U) B t * couple Y F = 0 := by
  have he : form (copyD U) B = right (form (gamma U) B) :=
    form_right _ (gamma_graded h).refl _
  rw [raised,he,sub_mul,Matrix.smul_mul,one_mul,right_app,couple,← mul_kronecker_mul,
    one_mul,plus_vacuum hv,kronecker_smul,sub_self]

omit [DecidableEq n] in
theorem first_raised (U : n → Op d) (B : Op n) (t : ℝ) :
    raised (copyC U) B t = left (raised (gamma U) B t) := by
  have he : form (copyC U) B = left (form (gamma U) B) := form_left _ _
  rw [raised,he,raised,map_sub,← Complex.coe_smul t (1:Op (d ⊕ d)),map_smul,map_one,Complex.coe_smul]

omit [DecidableEq n] in
theorem couple_sector (h : Legs U) (hz : Z.IsHermitian) (hc : ∀ i, Commute (U i) Z)
    (hy : Z*Y = Y) (F : Op d) (B : Op n) (t : ℝ) :
    let M := flow (mix (copyC U) (copyD U) B) t
    let S := switchPair U * (M * couple Y F)
    left (both Z) * S = S := by
  have hh := copyC_comm hz hc
  have he := copyD_comm Z U
  have hv : Commute (left (both Z)) (flow (mix (copyC U) (copyD U) B) t) :=
    (((mix_even _ _ _ _ 0 (fun i => cross_zero.mpr (hh i).symm)
      (fun i => cross_zero.mpr (he i).symm)).symm).smul_right _).exp_right
  dsimp only
  apply (copies h).sector _ hh he
  rw [← mul_assoc,hv.eq,mul_assoc,couple_left hy]

end Shell
end Kitaev
