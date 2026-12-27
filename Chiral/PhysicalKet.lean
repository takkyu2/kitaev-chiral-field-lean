module

public import Chiral.PhysicalPrice

/-!
# Pulling the trial columns back to the physical sector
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

namespace Col

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

variable {T R P A : Op d} {D : Ladder d} {E G : Axis → Op d} {a : Axis}

def trial (D : Ladder d) (P : Op d) (x : Col) := ket D x * P

theorem trial_sector {ch : Bool → Chain} (h : StarSystem P T A E G) (hf : Moving ch T R P D) (x : Col) :
    P * trial D P x = trial D P x := by
  rw [trial,← mul_assoc,(ket_comm hf x).symm.eq,mul_assoc,h.proj.isIdempotentElem.eq]

theorem trial_R (hp : P*R = R) (D : Ladder d) (x : Col) :
    trial D P x * R = ket D x * R := by rw [trial,mul_assoc,hp]

theorem act_R (ht : T*R = 0) (X : Op d) : action T X * R = T * (X * R) := by
  rw [action_eq,sub_mul,mul_assoc,mul_assoc,ht,mul_zero,sub_zero]

theorem priceAct_R (ht : T*R = 0) (hp : P*R = R) (E : Axis → Op d) (a : Axis)
    (D : Ladder d) (x : Col) :
    price T E a * trial D P x * R = priceAct T (E a) (ket D x) * R := by
  rw [mul_assoc,trial_R hp,price,priceAct,add_mul,add_mul,act_R ht,two_smul,two_smul,
    mul_assoc]

def exactX (A T B : Op d) (D : Ladder d) (x : Col) :=
  star (edgeAnnihilator A B) - priceAct T B (ket D x)

def exactY (A T B : Op d) (D : Ladder d) (x y : Col) :=
  1 + (4:ℝ) • (A * ket D x) - priceAct T B (ket D y)

theorem resW_R (h : StarSystem P T A E G) (ht : T*R = 0) (hp : P*R = R)
    (a : Axis) (D : Ladder d) (x : Col) :
    residualW P T A E a (trial D P x) * R = exactX A T (E a) D x * R := by
  rw [residualW,sub_mul,edge_inject h,mul_assoc,hp,priceAct_R ht hp,exactX,sub_mul]

theorem resZ_R (ht : T*R = 0) (hp : P*R = R) (E : Axis → Op d)
    (a : Axis) (A : Op d) (D : Ladder d) (x y : Col) :
    residualZ P T A E a (trial D P x) (trial D P y) * R = exactY A T (E a) D x y * R := by
  rw [residualZ,sub_mul,add_mul,hp,Matrix.smul_mul,mul_assoc,trial_R hp,priceAct_R ht hp,
    exactY,sub_mul,add_mul,one_mul,Matrix.smul_mul,mul_assoc]

theorem diff_sub {X Y V W : Op d} {a b : ℝ} (hx : ‖X-Y‖ ≤ a) (hv : ‖V-W‖ ≤ b) :
    ‖(X-V)-(Y-W)‖ ≤ a+b := by
  rw [show X-V-(Y-W) = X-Y-(V-W) by abel]
  exact (norm_sub_le _ _).trans (add_le_add hx hv)

theorem gram_transfer (hr : State R) {X Y : Op d} {r s t : ℝ}
    (hs : 0 ≤ s) (he : ‖X-Y‖ ≤ r) (hy : gram R 1 Y Y ≤ s^2) (ht : r+s ≤ t) :
    gram R 1 X X ≤ t^2 := by
  have hu := (norm_nonneg _).trans he
  have hh := gram_triangle hr zero_le_one hu hs (gram_unit_bound hr he) hy
  rw [sub_add_cancel] at hh
  exact hh.trans (pow_le_pow_left₀ (add_nonneg hu hs) ht _)

end Col

end Bath

end Defect
end Kitaev
