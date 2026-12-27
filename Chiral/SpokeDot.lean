module

public import Chiral.ColumnGram

/-!
# Sparse dot products without squaring the sum of differently scaled columns
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {ch : Bool → Chain} {D : Ladder d} {n m i : ℕ} {x y z : Col}

def cut (i : ℕ) : Col → Col × Col
  | v k => (v k,v 0)
  | br j l r => if j < i then cut i l else if i = j then (l,r) else (br j l r,v 0)

def dot : Col → Col → ℤ
  | v k, y => k * emptyKey y
  | br i l r, y =>
    let w := cut i y
    dot l w.1 + dot r w.2

theorem cut_valid (hy : valid m y = true) (i : ℕ) :
    valid 0 (cut i y).1 = true ∧ valid 0 (cut i y).2 = true := by
  induction y generalizing m with
  | v k => exact ⟨rfl,rfl⟩
  | br j l r il _ =>
    rw [cut]
    have hu := good_br.mp hy
    split
    · exact il hu.2.2.1
    split
    · exact ⟨good_mono hu.2.2.1 (Nat.zero_le _),good_mono hu.2.2.2 (Nat.zero_le _)⟩
    exact ⟨good_mono hy (Nat.zero_le _),rfl⟩

theorem cut_gram (hr : State R) (h : Moving ch T R P D)
    (hx : valid n (br i x z) = true) (hy : valid m y = true) :
    gram R 1 (realize D (br i x z)) (realize D y) =
      gram R 1 (realize D x) (realize D (cut i y).1) +
      gram R 1 (realize D z) (realize D (cut i y).2) := by
  have ht := good_br.mp hx
  have he (w : Col) (hw : valid (i+1) w = true) :
      gram R 1 (realize D (br i x z)) (realize D w) =
      gram R 1 (realize D x) (realize D w) + gram R 1 (realize D z) (realize D (v 0)) := by
    rw [leaf_zero,realize,gram_add,gr_perp h ht.2.1 hw]
    simp [gram,mean]
  induction y generalizing m with
  | v k => exact he _ rfl
  | br j l r il _ =>
    have hu := good_br.mp hy
    rw [cut]
    split
    next hj =>
      have hp : gram R 1 (realize D (br i x z)) (D j * realize D r) = 0 := by
        rw [gram_symm hr (star_one _)]
        exact gr_perp h hu.2.1 (good_br.mpr ⟨hj,ht.2⟩) _
      rw [show realize D (br j l r) = realize D l + D j * realize D r from rfl,gram_add',hp,add_zero]
      exact il hu.2.2.1
    split
    next hij =>
      subst j
      rw [realize,realize,gram_add,gram_add',gram_add',gr_perp h ht.2.1 hu.2.2.1,
          gr_same h ht.2.1 hu.2.2.2,gram_symm hr (star_one _) (realize D x) (D i * _),
          gr_perp h ht.2.1 ht.2.2.1,zero_add,add_zero]
    next hij => exact he _ (good_br.mpr ⟨by omega,hu.2⟩)

theorem gram_dot (hr : State R) (h : Moving ch T R P D)
    (hx : valid n x = true) (hy : valid m y = true) :
    gram R 1 (realize D x) (realize D y) = (dot x y:ℝ) := by
  induction x generalizing y n m with
  | v k => rw [realize,gram_real,dot,Int.cast_mul,gr_head hr h hy]
  | br i l r il ir =>
    have hu := good_br.mp hx
    have hv := cut_valid hy i
    rw [dot,Int.cast_add,cut_gram hr h hx hy,il hu.2.2.1 hv.1,ir hu.2.2.2 hv.2]

end Defect.Spokes
end Kitaev
