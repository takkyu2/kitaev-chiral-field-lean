module

public import Chiral.GaugeChange

/-!
# Agreement of the spin-induced hopping matrices away from the cuts
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open FluxBound
open Patch (cell)
variable {L : ℕ} [NeZero L] {i : Site L} {p : Cell L} {R : ℕ}

theorem link_agree {A B : Op (Cell L)}
    (ha : ∀ u v, 1 < rad u v → A u v = 0)
    (hb : ∀ u v, 1 < rad u v → B u v = 0)
    (he : ∀ u v, rad p u ≤ R → A u v = B u v) :
    Agree p R 1 (Matter.link A) (Matter.link B) := by
  constructor
  · rintro (u|u) (v|v) huv
    · rfl
    · change Complex.I * A u v = 0
      rw [ha u v huv,mul_zero]
    · change star (Complex.I * A v u) = 0
      change 1 < rad u v at huv
      rw [rad_symm] at huv
      rw [ha v u huv,mul_zero,star_zero]
    rfl
  rintro (u|u) (v|v) huv
  · rfl
  · change Complex.I * A u v = Complex.I * B u v
    rw [he u v (le_trans (Nat.le_succ _) huv)]
  · change star (Complex.I * A v u) = star (Complex.I * B v u)
    by_cases h1 : 1 < rad u v
    · rw [rad_symm] at h1
      rw [ha v u h1,hb v u h1]
    have := rad_triangle p u v
    change rad p u + 1 ≤ R at huv
    rw [he v u (by omega)]
  rfl

theorem link_identity : Agree p R 1 (Matter.link (1:Op (Cell L))) (Matter.link 1) := by
  have hv (u v : Cell L) (h : 1 < rad u v) : (1:Op (Cell L)) u v = 0 := by
    rw [Matrix.one_apply_ne]
    rintro rfl
    simp at h
  exact link_agree hv hv (fun _ _ _ => rfl)

theorem link_agreement (h : Corner i R p) (m : Bool → Bit) (k : Gauge L) (a : Bool) :
    Agree i.1 R 1 (Matter.link (shift L a k)) (Matter.link (twistedShift p m k a)) := by
  apply link_agree
  · intro u v huv
    have hv : v ≠ u + step a := by rintro rfl; exact huv.not_ge (rad_step u a)
    rw [shift,shift_entry,ite_eq_right hv]
  · intro u v huv
    have hv : v ≠ u + step a := by rintro rfl; exact huv.not_ge (rad_step u a)
    rw [twistedShift,Patch.move,Matrix.of_apply,ite_eq_right hv]
  intro u v hu
  rw [shift,shift_entry,twistedShift,Patch.move,Matrix.of_apply,line_clear h hu,mul_zero,
    sign₂_zero,mul_one]

theorem matrix_agree (h : Corner i R p) (m : Bool → Bit) (k : Gauge L) (x y κ : ℝ) :
    Agree i.1 R 2 (matrix k x y κ) (twistedMatrix p m k x y κ) := by
  have hx := link_agreement h m k false
  have hy := link_agreement h m k true
  have hz := link_identity (p := i.1) (R := R)
  have ha := ((hz.add (hx.smul x)).add (hy.smul y)).weaken (by decide : 1 ≤ 2)
  have hb := ((hx.mul hy).add (hy.mul hz)).add (hz.mul hx)
  have hc := ((hy.mul hx).add (hz.mul hy)).add (hx.mul hz)
  simp only [matrix,twistedMatrix,Matter.generator,Matter.massOp,Matter.current,Matter.loop,
    star_add,star_mul,Matter.link_star]
  exact ha.add (((hb.sub hc).smul Complex.I).smul κ)

end Paths
end Kitaev
