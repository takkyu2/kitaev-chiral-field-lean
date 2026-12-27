module

public import Chiral.TorusChart

/-!
# The relative overlap of two growing squares at any fixed displacement
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Filter Topology PlaneSpin SpinLimit WeakSpin Claim BulkCAR Paths
open scoped MatrixOrder

variable {Q : Input} {M e a F : ℝ} {X Y : Expr} {p q : Tile}

def meetChart (L : ℕ) (p : Tile) := (chart L).filter (fun q => q+p ∈ chart L)

def overlap (L : ℕ) (p : Tile) : ℝ := (meetChart L p).card / ((L:ℝ)*L)

theorem overlap_bounds (L : ℕ) (p : Tile) : 0 ≤ overlap L p ∧ overlap L p ≤ 1 := by
  have hh : (meetChart L p).card ≤ L*L := (Finset.card_le_card
    (Finset.filter_subset _ _)).trans_eq (chart_card L)
  unfold overlap
  refine ⟨by positivity,?_⟩
  by_cases h : L = 0
  · simp [h]
  rw [div_le_one (by positivity)]
  exact_mod_cast hh

theorem overlap_inside {L : ℕ} (h : 2 * size p ≤ L) :
    chart (L - 2*size p) ⊆ meetChart L p := by
  intro q hq
  simp only [meetChart,Finset.mem_filter,chart,Finset.mem_product,interval,Finset.mem_Ico,
    Prod.fst_add,Prod.snd_add] at hq ⊢
  unfold size at *
  omega

theorem overlap_limit (p : Tile) : Tendsto (fun L => overlap L p) atTop (𝓝 1) := by
  have ht : Tendsto (fun L : ℕ => (2 * (size p:ℝ)) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun L : ℕ => (1 - 2 * (size p:ℝ) / L)^2) atTop (𝓝 1) := by
    simpa using (ht.const_sub 1).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds _
    (Eventually.of_forall (fun L => (overlap_bounds L p).2))
  filter_upwards [eventually_gt_atTop (2*size p)] with L hL
  have hp := (chart_card _).symm.le.trans (Finset.card_le_card (overlap_inside hL.le))
  have hl' : 0 < (L:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hL
  rw [overlap,← div_self hl'.ne',← sub_div,div_pow,sq,sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (↑(L-2*size p) : ℝ) = L-2*(size p:ℝ) := by
    rw [Nat.cast_sub hL.le,Nat.cast_mul,Nat.cast_ofNat]
  rw [← he]
  exact_mod_cast hp

end Clustering
end Kitaev
