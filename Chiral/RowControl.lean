module

public import Chiral.CommGrowth
public import Chiral.Layers

/-!
# Row estimates from the meeting of two finite supports
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

variable {a b c v : ℝ} {w : Index (Site L) → ℝ}

def cost (r : ℕ) (b c : ℝ) := 128 * ((r:ℝ)+1)^4 * b * c

theorem cost_nonneg (r : ℕ) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ cost r b c := by
  unfold cost; positivity

theorem index_close {x j : Index (Site L)}
    (hx : rad x.1.1 p ≤ r) (hj : j ∈ region p r) :
    rad x.1.1 j.1.1 ≤ 2*r :=
  (rad_triangle _ p _).trans ((Nat.add_le_add hx (region_mem.mp hj)).trans_eq (two_mul _).symm)

def Ratio (w : Index (Site L) → ℝ) (r : ℕ) (c : ℝ) : Prop :=
  ∀ x j, rad x.1.1 j.1.1 ≤ 2*r → w x ≤ c * w j

theorem inside_row (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c) (hr : Ratio w r c)
    (h : Piece (p,false) r A b) {x : Index (Site L)} (hx : rad x.1.1 p ≤ r)
    (ha : 0 ≤ a) (ht : ∀ j, w j * ‖bracket (gen j) V‖ ≤ a) :
    w x * ‖bracket (bracket (gen x) A) V‖ ≤ 2*b * (16*((r:ℝ)+1)^2 * (c*a)) := by
  have hg : Local (p,false) r (gen x) :=
    Local.single x.1 _ (by exact (rad_symm p _).trans_le hx)
  have hh : ‖bracket (gen x) A‖ ≤ 2*b := by
    apply (bracket_le _ _).trans
    rw [gen_norm,mul_one]; exact mul_le_mul_of_nonneg_left h.size (by norm_num)
  apply (mul_le_mul_of_nonneg_left (localized (hg.comm h.loc) V) (hw x)).trans
  rw [mul_left_comm,Finset.mul_sum]
  refine mul_le_mul hh ?_ (Finset.sum_nonneg (fun j _ => mul_nonneg (hw _) (norm_nonneg _)))
    ((norm_nonneg _).trans hh)
  have hu (j) (hj : j ∈ region p r) : w x * ‖bracket (gen j) V‖ ≤ c*a := by
    apply (mul_le_mul_of_nonneg_right (hr _ _ (index_close hx hj)) (norm_nonneg _)).trans
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ht _) hc
  apply (Finset.sum_le_card_nsmul (region p r) _ _ hu).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast region_card p r

theorem outside_row {x : Index (Site L)} (h : Local (p,false) r A)
    (hx : p ∉ cells x.1.1 r) : bracket (gen x) A = 0 := by
  have hh : x ∉ region p r := by
    rw [region_mem,rad_symm]; exact mt cells_mem.mpr hx
  exact sub_eq_zero.mpr (outside h x hh).symm.eq

theorem sum_row {α : Type} (T : Finset α) (F : α → Obs L) (X V : Obs L) :
    bracket (bracket X (∑ i ∈ T, F i)) V = ∑ i ∈ T, bracket (bracket X (F i)) V := by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,sub_mul,mul_sub]

theorem Layer.row (h : Layer A r b) (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c)
    (hr : Ratio w r c) : RowBound A gen w (cost r b c) := by
  have hb := h.nonneg
  obtain ⟨F,rfl,hF⟩ := h
  intro V a ha ht x
  let T := cells x.1.1 r
  have he : bracket (gen x) (∑ p, F p) = bracket (gen x) (∑ p ∈ T, F p) := by
    simp only [bracket,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ T)
      (fun p _ hp => outside_row (hF p).loc hp)).symm
  rw [he,sum_row]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw _)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_card_nsmul T _ _ (fun p hp =>
    inside_row hw hc hr (hF p) (cells_mem.mp hp) ha ht)).trans
  rw [nsmul_eq_mul]
  have hT : (T.card:ℝ) ≤ 4*((r:ℝ)+1)^2 := by exact_mod_cast cells_card x.1.1 r
  apply (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ 2*b * (16*((r:ℝ)+1)^2 * (c*a)))).trans_eq
  unfold cost; ring

theorem row_sum {α : Type} (T : Finset α) (F : α → Obs L) (k : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ i ∈ T, RowBound (F i) gen w (k i)) :
    RowBound (∑ i ∈ T, F i) gen w (∑ i ∈ T, k i) := by
  intro V a ha ht x
  rw [sum_row,Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => h i hi _ _ ha ht x)

end Propagation
end Kitaev
