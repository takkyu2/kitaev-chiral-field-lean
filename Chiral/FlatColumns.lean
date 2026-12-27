module

public import Chiral.LocalGauge
public import Chiral.SliceColumns
public import Chiral.Covariance

/-!
# Reduction of an arbitrary clean-window column to one fixed flat sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {r s : ℕ} {X : Obs L}
variable {A : Gauge L → Op (Pin L)} {P : Gauge L → Obs L}
variable {g k : Gauge L} {a : ℝ}

structure Embedded (k : Gauge L) (D : Op (Pin L)) (Y : Obs L) : Prop where
  proj : IsStarProjection Y
  inside : sector k * Y = Y
  empty : form leg D * Y = 0

theorem SliceTest.embed {B : Op (Pin L)} {U Y : Obs L} (h : SliceTest g p s B Y)
    (ht : Away p s U) (he : ht.change g = k) :
    Embedded k (dress ht.gauge B) (dress U Y) := by
  refine ⟨proj_dress ht.unit h.proj,?_,?_⟩
  · rw [← he,← ht.on_sector,← dress_mul ht.unit,h.left]
  rw [← ht.form_action,← dress_mul ht.unit,h.kill]
  simp [dress]

theorem flat_columns (hL : 2 ≤ L) (hl : Even L) (hr : r+2 ≤ s) (hs : s < L/2)
    (hp : ∀ g, SliceTest g p s (A g) (P g))
    (hx : Local (p,false) r X) (hh : star X = X)
    (ha : 0 ≤ a) (hk : Live k) (x y κ : ℝ)
    (hv : ∀ g : Gauge L, ∀ D ∈ unitary (Op (Pin L)),
      (∀ l, Commute D (pad p l)) →
      Agree p (s-1) 2 (matrix k x y κ) (dress D (matrix g x y κ)) →
      ∀ Y, Embedded k (dress D (A g)) Y → ‖X * Y‖ ≤ a) :
    ‖X * ∑ g, P g‖ ≤ a := by
  apply sum_columns hL hl hr (by omega) hp hx hh ha
  intro g hg
  have hc : clear p s g := Classical.byContradiction fun hd => hg ((hp g).clean hd)
  have hn : sector g ≠ 0 := by
    intro hz
    apply hg
    rw [← (hp g).left,hz,zero_mul]
  obtain ⟨U,ht,he⟩ := to_live hL hl hs hc hn hk
  have hb := ht.matrix_fit (s := s-1) (by omega) g x y κ
  rw [he] at hb
  have hlc : Local (p,false) s X := fun j hj => hx j (lt_of_le_of_lt (by omega) hj)
  rw [← norm_dress ht.unit (X*P g),dress_mul ht.unit,ht.fixes hlc]
  have hd (l : ℕ) : Commute ht.gauge (pad p l) := by
    rw [Commute,SemiconjBy,Away.gauge,pad,rd,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  exact hv g _ ht.gauge_unit hd hb _ ((hp g).embed ht he)

end Shell
end Kitaev
