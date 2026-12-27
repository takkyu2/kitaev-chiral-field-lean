module

public import Chiral.PhysicalCopy

/-!
# Projection onto the physical vacuum under exact exchange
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

variable {Z : Op d}

def switchPair (U : n → Op d) :=
  star (flow (rotor (copyC U) (copyD U)) (Real.pi/2))

theorem couple_left (hz : Z * Y = Y) (P : Op d) :
    left (both Z) * couple Y P = couple Y P := by
  rw [left_app,couple,← mul_kronecker_mul,one_mul,both_plus hz]

omit [Fintype n] [DecidableEq n] in
theorem copyC_comm (hh : Z.IsHermitian) (hc : ∀ i, Commute (U i) Z) (i : n) :
    Commute (left (both Z)) (copyC U i) := (both_gamma hh i (hc i)).map left

omit [Fintype n] [DecidableEq n] in
theorem copyD_comm (Z : Op d) (U : n → Op d) (i : n) :
    Commute (left (both Z)) (copyD U i) := (tensor_comm (both_grade _).symm _).symm

theorem switched_vacuum (h : Legs U) (r : n) (hz : IsStarProjection Z)
    (hc : ∀ i, Commute (U i) Z) (hp : Polar B)
    (hf : TwoGap F (clamp Z (form U B))) (hy : Z * Y = Y) :
    left (plus F) * (switchPair U * couple Y F) = switchPair U * couple Y F := by
  have hh : Z.IsHermitian := hz.isSelfAdjoint
  have ha : Commute Z (star (U r)) := by
    have ht := congrArg star (hc r).eq
    rwa [star_mul,star_mul,hh.star_eq] at ht
  obtain ⟨-,-,hk⟩ := clamp_support hz (form_commutes hh hc B) hf
  have he := (copies h).exchange (copy_empty ((empty_iff hp).mpr hk) Y)
  rw [empty_iff hp] at he
  rw [show form (copyC U) B = left (form (gamma U) B) from form_left _ _] at he
  exact tensor_support (gamma_support h hp r ha hf) _
    ((copies h).sector (couple_left hy F) (copyC_comm hh hc) (copyD_comm Z U) _) he

theorem lifted_plus (hv : V ∈ unitary (Op d)) (X F : Op d) :
    lifted hv X * left (plus F) = left (plus (X*F)) := by
  rw [lifted,← map_mul]
  simp [extend_apply,plus,fromBlocks_multiply]

theorem lift_column (hv : V ∈ unitary (Op d)) {S : Op (Duplex d)}
    (hs : left (plus F) * S = S) (hn : ‖S‖ ≤ 1) (X : Op d) :
    ‖lifted hv X * S‖ ≤ ‖X*F‖ := by
  rw [← hs,← mul_assoc,lifted_plus]
  exact (contract_right hn _).trans ((NonUnitalStarAlgHom.norm_apply_le left (plus (X*F))).trans_eq (norm_plus _))

end Shell
end Kitaev
