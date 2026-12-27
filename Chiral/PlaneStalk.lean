module

public import Chiral.PlaneThread

/-!
# Bonds from the untwisted local Clifford coordinates on a planar patch
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana FluxBound Paths Wick Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}


def stalk (g : Gauge L) (c : Cell L) (r : Tile) (u : Bool) :=
  thread g c r • leg (Wick.point (c+delta L r,u))

theorem stalk_unit (hl : Even L) (hg : nflux g = 0) (c : Cell L) (r : Tile) (u : Bool) :
    stalk g c r u ∈ unitary (Obs L) := by
  constructor <;> simp only [stalk,star_smul,thread_real hl hg,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,thread_sq hl hg,one_smul,((legs L).unit _).1,((legs L).unit _).2]

theorem stalk_ab (hl : Even L) (hg : nflux g = 0) (c : Cell L) (p q : Tile) :
    (-Complex.I) • (star (stalk g c p false)*stalk g c q true) =
      (thread g c p*thread g c q) • (Paths.segment (c+delta L p) (c+delta L q)*az (c+delta L q)) := by
  change (-Complex.I) • (star (thread g c p • leg (Sum.inl (c+delta L p))) *
    (thread g c q • leg (Sum.inr (c+delta L q)))) = _
  rw [star_smul,thread_real hl hg,Matrix.smul_mul,Matrix.mul_smul,leg_AB]
  rw [← mul_smul (thread g c p) (thread g c q),smul_comm (-Complex.I),
    smul_smul (-Complex.I),neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem stalk_bond (hl : Even L) (hg : nflux g = 0) (c : Cell L) (r : Tile) (a : Axis) :
    (-Complex.I) • (star (stalk g c r false)*stalk g c (r+shift a) true) * sector g =
      pair (bond L (c+delta L r) a) a * sector g := by
  rw [stalk_ab hl hg]
  have ht (d : Bool) : thread g c r*thread g c (r+shift (axis d)) =
      sg (g (c+delta L r,d)) := by
    rw [thread_step hl hg,← mul_assoc,thread_sq hl hg,one_mul]
  have he (d : Bool) :
      (thread g c r*thread g c (r+shift (axis d))) •
      (Paths.segment (c+delta L r) (c+delta L (r+shift (axis d))) *
        az (c+delta L (r+shift (axis d)))) * sector g =
      pair (bond L (c+delta L r) (axis d)) (axis d) * sector g := by
    rw [ht d,delta_add,delta_shift,← add_assoc,
      show offset L (axis d) = step d by cases d <;> rfl,← edge_joint,edge_bond]
  fin_cases a
  · exact he false
  · exact he true
  change (thread g c r*thread g c (r+0)) •
    (Paths.segment (c+delta L r) (c+delta L (r+0))*az (c+delta L (r+0))) * _ =
      sa (c+delta L r) 2 * sb ((c+delta L r)+0) 2 * _
  rw [add_zero,thread_sq hl hg,one_smul,Paths.segment_diag,one_mul,add_zero]
  rfl

theorem stalk_ba (hl : Even L) (hg : nflux g = 0) (c : Cell L) (p q : Tile) :
    star (stalk g c p true)*stalk g c q false = -(star (stalk g c q false)*stalk g c p true) := by
  simp only [stalk,star_smul,thread_real hl hg,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [(legs L).skew _ _ (by simp [Wick.point]),mul_comm (thread g c p),smul_neg]

end PlaneSpin
end Kitaev
