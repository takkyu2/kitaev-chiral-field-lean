module

public import Chiral.PlaneView

/-!
# Stabilization of every finite patch on large tori
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter
open scoped MatrixOrder

variable {i j : Strip} {p q : Tile} {a b : Axis} {z w : ℂ}
variable {u v l : List Letter}


theorem cast_increasing {x y : ℤ} (h : x < y) :
    ∀ᶠ t in large, (x : ZMod t.side) ≠ (y : ZMod t.side) := by
  filter_upwards [eventually_large ((y-x).toNat+1)] with t ht
  intro he
  have hh : (((y-x).toNat : ℕ) : ZMod t.side) = 0 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub,he,sub_self]
  have := Nat.le_of_dvd (by omega : 0 < (y-x).toNat)
    ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  omega

theorem cast_exact (x y : ℤ) :
    ∀ᶠ t in large, (x : ZMod t.side) = (y : ZMod t.side) → x = y := by
  obtain h|h|h := lt_trichotomy x y
  · exact (cast_increasing h).mono fun _ hh he => (hh he).elim
  · exact Eventually.of_forall fun _ _ => h
  exact (cast_increasing h).mono fun _ hh he => (hh he.symm).elim

theorem point_exact (p q : Tile) :
    ∀ᶠ t in large, t.point p = t.point q → p = q := by
  filter_upwards [cast_exact p.1 q.1,cast_exact p.2 q.2] with t h₁ h₂
  intro he
  have hu : ((p.1:ZMod t.side),(p.2:ZMod t.side)) = ((q.1:ZMod t.side),(q.2:ZMod t.side)) := by
    unfold View.point at he
    split at he
    · exact sub_right_inj.mp he
    exact add_left_cancel he
  exact Prod.ext (h₁ (congrArg Prod.fst hu)) (h₂ (congrArg Prod.snd hu))

theorem site_exact (i j : Strip) :
    ∀ᶠ t in large, t.site i = t.site j → i = j := by
  filter_upwards [point_exact i.1 j.1] with t ht
  intro he
  refine Prod.ext (ht (congrArg Prod.fst he)) ?_
  have hx : xor t.flip i.2 = xor t.flip j.2 := congrArg Prod.snd he
  cases h : t.flip <;> simpa [h] using hx

theorem face_exact (p q : Tile) :
    ∀ᶠ t in large, t.face p = t.face q → p = q := by
  filter_upwards [point_exact p q] with t ht
  intro he
  apply ht
  unfold View.face at he
  split at he
  · exact sub_left_inj.mp he
  exact he

end PlaneSpin
end Kitaev
