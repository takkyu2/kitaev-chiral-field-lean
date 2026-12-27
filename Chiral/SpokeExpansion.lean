module

public import Chiral.SpokeStar
public import Chiral.OneEdge

/-!
# Oriented first variation of the three-edge Gram expression
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Wick
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {lo hi u : ℝ}

/-- Twice the edge contribution, linearized only in the ket errors. -/
def firstVariation (R B X z y : Op d) : ℝ :=
  2*gram R B z y - 2*scalar R z +
  2*(2*gram R B (X-z) y - gram R 1 (X-z) 1)

theorem split_pair (hr : State R) (hb : star B = B) (X z Y y : Op d) :
    firstVariation R B X z y + firstVariation R B Y y z +
      4*gram R B (X-z) (Y-y) =
      4*gram R B X Y - 2*scalar R X - 2*scalar R Y := by
  have hs (Z : Op d) : gram R 1 Z 1 = scalar R Z := by
    rw [gram_symm hr (star_one _)]
    simp [gram,scalar]
  simp only [firstVariation,gram_sub,gram_sub']
  simp only [hs]
  rw [gram_symm hr hb y z,gram_symm hr hb Y z]
  ring

theorem split_error (hr : State R) (hb : 0 ≤ B)
    (X z : Axis → Op d) (he : ∀ i, gram R B (X i-z i) (X i-z i) ≤ u) :
    let D (i : Axis) := X i - z i
    (-3)*u ≤ 2*(gram R B (D 0) (D 2) + gram R B (D 1) (D 0) + gram R B (D 2) (D 1)) ∧
    2*(gram R B (D 0) (D 2) + gram R B (D 1) (D 0) + gram R B (D 2) (D 1)) ≤ 6*u := by
  intro D
  have hs := gram_symm hr (show star B = B from hb.isSelfAdjoint)
  have hn := gram_nn hr hb (D 0 + D 1 + D 2)
  have hp (i j : Axis) := gram_nn hr hb (D i - D j)
  have hh (i : Axis) : gram R B (D i) (D i) ≤ u := he i
  simp only [gram_add,gram_add',hs (D 2) (D 0),hs (D 0) (D 1),hs (D 1) (D 2)] at hn
  have ht (i j : Axis) : gram R B (D i) (D j) ≤ u := by
    have hw := hp i j
    rw [gram_sub,gram_sub' R B (D i) (D j) (D i),gram_sub' R B (D i) (D j) (D j),
      hs (D j) (D i)] at hw
    linarith only [hw,hh i,hh j]
  constructor
  · linarith only [hn,hh 0,hh 1,hh 2]
  · linarith only [ht 0 2,ht 1 0,ht 2 1]

/-- The sign-asymmetric remainder uses positivity on the common component. -/
theorem interval (hr : State R) (hb : 0 ≤ B) (X z : Axis → Op d)
    (he : ∀ i, gram R B (X i-z i) (X i-z i) ≤ u)
    (hv : ∀ i j, i ≠ j → firstVariation R B (X i) (z i) (z j) ∈ Set.Icc lo hi) :
    2 * angular R B X ∈ Set.Icc (lo-u) (hi+2*u) := by
  have hh := split_error hr hb X z he
  dsimp only at hh
  have hp (i j : Axis) (hij : i ≠ j) :
      lo+lo + 4*gram R B (X i-z i) (X j-z j) ≤
        4*gram R B (X i) (X j) - 2*scalar R (X i) - 2*scalar R (X j) ∧
      4*gram R B (X i) (X j) - 2*scalar R (X i) - 2*scalar R (X j) ≤
        hi+hi + 4*gram R B (X i-z i) (X j-z j) := by
    rw [← split_pair hr hb.isSelfAdjoint (X i) (z i) (X j) (z j)]
    exact ⟨add_le_add (add_le_add (hv i j hij).1 (hv j i hij.symm).1) le_rfl,
      add_le_add (add_le_add (hv i j hij).2 (hv j i hij.symm).2) le_rfl⟩
  unfold angular
  constructor <;> linarith only [hp 0 2 (by decide),hp 1 0 (by decide),hp 2 1 (by decide),hh]

end Defect.Spokes
end Kitaev
