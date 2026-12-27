module

public import Chiral.RowCost
public import Chiral.MaskCapture

/-!
# Clifford vacuum equations on a central ball for the high-frequency cutoff
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Bloch
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {A B X : Op n} {P : Op d} {i : n}

theorem row_residual [Nonempty d] (h : Legs U) (ha : IsStarProjection A)
    (hp : IsStarProjection P) (he : form U A * P = 0) (X : Op n) (i : n) :
    ‖row U X i * P‖ ≤ 2*‖X*(1-A)‖ := by
  have hh : row U (X*(1-A)) i = row U X i - row U (X*A) i := by
    rw [mul_sub,mul_one]
    simp only [Majorana.row,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
  have hv := (contract_right (Swap.proj_norm hp) _).trans (row_norm h (X*(1-A)) i)
  rwa [hh,sub_mul,row_kill ha he,sub_zero] at hv

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {x y κ t C : ℝ} {j m r s l : ℕ} {D : Op (Pin L)}

omit [Fintype d] [DecidableEq d] in
theorem row_local (U : Pin L → Op d) (X : Op (Pin L)) {i : Pin L}
    (hi : rad p (Patch.cell i) ≤ s) : row U (pad p s*X) i = row U X i := by
  simp [Majorana.row,pad_mul_entry,near,hi]

theorem high_rows [Nonempty d] {U : Pin L → Op d} (hu : Legs U)
    {S : Op (Pin L)} (hS : IsStarProjection S) (hp : IsStarProjection P)
    (he : form U S * P = 0) {B : Op (Pin L)} (hb : star B = B)
    {a : ℝ} (ha : ‖(1-S)*(B*pad p s)‖ ≤ a)
    {i : Pin L} (hi : rad p (Patch.cell i) ≤ s) :
    ‖row U B i * P‖ ≤ 2*a := by
  rw [← row_local U B hi]
  apply (row_residual hu hS hp he _ i).trans
  rw [← norm_star,star_mul,hS.one_sub.isSelfAdjoint.star_eq,
    star_mul,hb,(pad_proj _ _).isSelfAdjoint.star_eq]
  exact mul_le_mul_of_nonneg_left ha (by norm_num)

theorem MaskCost.undetected (h : MaskCost l C) (hL : 2 ≤ L)
    (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hm : 0 < m) (hn : l ≤ m) (ht : 0 < t) (hr : 4*m ≤ radius r j)
    (hs : s+2*m ≤ radius r j)
    (hu : D ∈ unitary (Op (Pin L))) (hd : Commute D (pad p s))
    {R : ℕ} (hR : radius r j ≤ R)
    (ha : Agree p R 2 (matrix k x y κ) (dress D (matrix g x y κ)))
    {Y : Obs L} (he : Embedded k (dress D (chosen (modeFilter g x y κ t) (radius r) p j)) Y)
    {i : Pin L} (hi : rad p (Patch.cell i) ≤ s) :
    ‖row leg (high k x y κ (threshold t j)) i * Y‖ ≤
      12*3^j * spent C (threshold t j) l m := by
  have hp := proj_dress hu ((cover_modes g x y κ r ht).proj p j)
  apply (high_rows (legs L) hp he.proj he.empty (Chart.star_eval _ _)
    (h.flat_capture hL hx hy hk hm hn ht hr hs hu hd hR ha) hi).trans_eq
  ring

end Shell
end Kitaev
