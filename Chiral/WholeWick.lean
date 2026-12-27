module

public import Chiral.WholeMixture
public import Chiral.WholeLimit

/-!
# All physical moments on the whole integer lattice along the gapped path
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}
variable {Q : Input}
variable {C F : ℝ} {s : Cell L → ℝ}
open FinalStep
open Continuation
variable {m : ℝ} {T : SitePath L} {A : unitInterval → Obs L}
open Effective
variable {σ : ℝ} {G : Frame (Space L)} {d : ℕ → ℝ} {j : unitInterval}

theorem Chosen.full_wick (h : Chosen Q q c r τ) :
    BulkCAR.FullWick Q Q.model.ax Q.model.ay Q.model.mass Q.response := by
  intro l ε hε
  have hv := regular_occupied h.ref.hx h.ref.hy h.ref.mass
  filter_upwards [eventually_ge_atTop (sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass),
    BulkCAR.wick_limit_signed hv l (show 0 < ε/3 by positivity)] with L hL hh
  intro inst hl A d hf j G R hG hR
  have hs := size_ge hL
  obtain ⟨D,hD⟩ := eigenbasis_exists (h.road_herm hs 0)
  have he := h.norm_road hs hD
  rw [Q.reference] at he
  have hu := (hf.2.2.1 j).1
  have hb := hf.2.2.2.2 j D G hD hG
  obtain ⟨w,t,hw,hn,hc⟩ := BulkCAR.mixture h.ref hl hL he hu hb hR
  let d₀ := QuasiFree.wick (BulkCAR.pairing (occupied Q.model.ax Q.model.ay Q.model.mass)) l
  have hd : ∑ a, w a * d₀ = d₀ := by rw [← Finset.sum_mul,hw,one_mul]
  change ‖mean R (BulkCAR.observed (A j) l) - d₀‖ ≤ ε
  rw [hc,← hd,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _a : Fin 3, ε/3)
  · apply Finset.sum_le_sum
    intro a _
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul (hn a) (hh hl (t a)) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  simp
  linarith

end WeakSpin
end Kitaev
