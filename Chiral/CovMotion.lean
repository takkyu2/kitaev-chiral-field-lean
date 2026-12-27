module

public import Chiral.DiskLayers
public import Chiral.SheetMotion
public import Chiral.SwapSpin

/-!
# A uniform linear modulus for covariances on sufficiently fine tori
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


theorem diagonal_bound (g : Gauge L) (v : Cell L → ℂ) (p q : Cell L) :
    ‖dress (orbital g) (Matrix.diagonal v) p q‖ ≤ avg (fun i => ‖v i‖) := by
  rw [dress,Matrix.mul_apply,avg,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_diagonal,Matrix.star_apply,norm_mul,norm_mul,norm_star,orbital_entry,orbital_entry,
    ← inv_pow]
  exact le_of_eq (by ring)

theorem bundle_bound (g : Gauge L) (A : Cell L → Op (Fin 2))
    (hh : ∀ i j, avg (fun k => ‖A k i j‖) ≤ d) (i j : Pin L) :
    ‖bundle (orbital g) A i j‖ ≤ d := by
  have hs (i j : Fin 2) (p q : Cell L) :=
    (diagonal_bound g (fun k => A k i j) p q).trans (hh i j)
  cases i <;> cases j <;>
    simp [bundle,dress,FluxBound.twice,fibres,star_eq_conjTranspose,fromBlocks_multiply,
      fromBlocks_conjTranspose] <;> exact hs _ _ _ _

def CellCost (d : ℝ) (L : ℕ) [NeZero L] :=
  ∀ (g : Gauge L) (x y κ : ℝ), Near x → Near y →
    ∀ v : Cell L → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 2 ∧ bandHalf g x y κ i * v i ≤ d) →
      avg v ≤ 2*10^13*d

theorem cov_bound (hl : Even L) (hf : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (ha : Near a) (hb : Near b) (ht : τ ≠ 0) (hs : shiftSize x y κ a b τ ≤ d)
    (hh : CellCost (6*d) L) (i j : Pin L) :
    ‖cov g x y κ i j - cov g a b τ i j‖ ≤ 12*10^13*d := by
  have he : (1-cov g x y κ) - (1-cov g a b τ) = cov g a b τ-cov g x y κ :=
    sub_sub_sub_cancel_left _ _ _
  rw [norm_sub_rev,← Matrix.sub_apply,← he,cov,cov,occupied_on_grid hl hf hx hy hk,
    occupied_on_grid hl hf ha hb ht,← bundle_sub]
  apply bundle_bound
  intro l r
  apply le_trans _ (le_of_eq (show 2*10^13*(6*d) = 12*10^13*d by ring))
  apply hh g x y κ hx hy
  intro k
  have hm := occupied_motion hx hy hk ha hb ht (eigenphase_unit g false k.1)
    (eigenphase_unit g true k.2) l r
  exact ⟨norm_nonneg _,hm.1,hm.2.trans (by gcongr)⟩


theorem new_slice (hL : 2^246 ≤ L) (hl : Even L) (ha : Near a) (hb : Near b) (ht : τ ≠ 0)
    (hs : |τ| ≤ Patch.maxMass 80) (hp : Slice g x y κ P) (hn : P ≠ 0) :
    ∃ Q, Slice g a b τ Q ∧ Q ≠ 0 := by
  obtain ⟨Q,hq⟩ := sector_slice hL hl ha hb ht hs g
  refine ⟨Q,hq,fun h => hn ?_⟩
  have ht : trace P = 0 := hp.dim.trans (hq.dim.symm.trans (by rw [h,trace_zero]))
  exact (nonneg_iff_posSemidef.mp hp.proj.nonneg).trace_eq_zero_iff.mp ht

theorem jet_shift (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hp : Slice g x y κ P) (hn : P ≠ 0)
    (ha : Near a) (hb : Near b) (ht : τ ≠ 0) (hq : Slice g a b τ Q) (ho : Q ≠ 0)
    (hd : 0 ≤ d) (hs : shiftSize x y κ a b τ ≤ d) (hh : CellCost (6*d) L)
    (hr : r < L/2) (hX : Local (p,false) r X) (i j : Pin L) :
    ‖mean (plus Q) (testJet g p i j X)-mean (plus P) (testJet g p i j X)‖ ≤
      10^18 * ((r:ℝ)+1)^4*d*‖X‖ := by
  have hv := cov_bound hl (hp.present hn).1 hx hy hk ha hb ht hs hh
  apply (jet_patch hL hl hx hy hk hp hn ha hb ht hq ho (by positivity) hv hr hX i j).trans
  calc
    _ ≤ 16*(2*Shell.area r)^2*(12*10^13*d)*‖X‖ := by
      gcongr; exact card_pins _ _
    _ = (12288*10^13)*((r:ℝ)+1)^4*d*‖X‖ := by unfold Shell.area; ring
    _ ≤ _ := by gcongr; norm_num

end PlaneSpin
end Kitaev
