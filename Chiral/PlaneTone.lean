module

public import Chiral.EchoJet
public import Chiral.WaveResponse

/-!
# Four external waves in oriented coordinates
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

def tone (x y : ℝ) (e : Bool) (o : Tile) :=
  star (theta (Soft.apex x y e).1 (Soft.apex x y e).2 o)

theorem tone_unit (hx : Near x) (hy : Near y) (e : Bool) (o : Tile) :
    ‖tone x y e o‖ = 1 := by
  have ht := Soft.apex_spec hx hy e
  simp [tone,theta,ht.1,ht.2.1]

theorem tone_star (x y : ℝ) (e : Bool) (o : Tile) :
    star (tone x y e o) = tone x y (!e) o := by
  have hh (a : ℂ) (b : ℤ) : star (a^b) = (star a)^b :=
    map_zpow₀ (starRingEnd ℂ) _ _
  cases e <;> simp only [tone,theta,Soft.apex,posNode,negNode,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,ite_true,ite_false,star_mul',hh,star_star]

theorem tone_add (hx : Near x) (hy : Near y) (e : Bool) (o q : Tile) :
    tone x y e (o+q) = tone x y e o * tone x y e q := by
  have ht := Soft.apex_spec hx hy e
  rw [tone,tone,tone,theta_add (norm_ne_zero_iff.mp (ht.1.trans_ne one_ne_zero))
    (norm_ne_zero_iff.mp (ht.2.1.trans_ne one_ne_zero)),star_mul']

theorem tone_zero (x y : ℝ) (e : Bool) : tone x y e 0 = 1 := by simp [tone,theta]

theorem tone_neg (hx : Near x) (hy : Near y) (e : Bool) (o : Tile) :
    tone x y e (-o) = tone x y (!e) o := by
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp (show ‖tone x y e o‖ ≠ 0 by rw [tone_unit hx hy]; norm_num))
  rw [← tone_add hx hy,add_neg_cancel,tone_zero,← tone_star,scalar_phase _ (tone_unit hx hy e o)]

theorem tone_shift (_hx : Near x) (_hy : Near y) (e : Bool) :
    tone x y e (shift 0) = star (Soft.apex x y e).1 ∧
      tone x y e (shift 1) = star (Soft.apex x y e).2 ∧ tone x y e (shift 2) = 1 := by
  simp [tone,theta,shift]

end PlaneSpin
end Kitaev
