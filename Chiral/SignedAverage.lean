module

public import Chiral.AnchorWave
public import Chiral.PairingWeights

/-!
# Gauge-independent contraction at signed offsets
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft PlaneSpin Effective
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {h : Gauge t.side} {u : t.side = L} {V : Effective.Symbol}
open MeasureTheory

def branch (b : Bool) : Fin 2 := if b then 1 else 0

def signedKernel (V : Effective.Symbol) (i j : Strip) (z : Momentum) :=
  theta z.1 z.2 i.1 * V z.1 z.2 (branch i.2) (branch j.2) * star (theta z.1 z.2 j.1)

def twistPoint (g : Gauge L) : Momentum :=
  (⟨twist g false,mem_sphere_zero_iff_norm.mpr (Paths.twist_norm _ _)⟩,
    ⟨twist g true,mem_sphere_zero_iff_norm.mpr (Paths.twist_norm _ _)⟩)

theorem identify (ht : t.flip = false) (i : Strip) :
    t.pin i = Effective.side (branch i.2) (t.center + PlaneSpin.delta t.side i.1) ∧
    t.align h i = thread h t.center i.1 := by
  rcases i with ⟨r,b⟩
  cases b <;> simp [View.pin,View.align,View.site,View.sign,View.point_eq,View.signed,ht,
    branch,Effective.side,Wick.point]

theorem signed_average (hl : Even t.side) (hg : nflux h = 0) (ht : t.flip = false)
    (V : Effective.Symbol) (i j : Strip) :
    t.align h i * bundle (orbital h)
      (fun k => V (eigenphase h false k.1) (eigenphase h true k.2)) (t.pin i) (t.pin j) *
        t.align h j = sampleAvg t.side (signedKernel V i j) (twistPoint h) := by
  obtain ⟨hi,ha⟩ := identify (h := h) ht i
  obtain ⟨hj,hb⟩ := identify (h := h) ht j
  rw [hi,hj,ha,hb,bundle_entry,Finset.mul_sum,Finset.sum_mul,sampleAvg,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have e (a b c d e : ℂ) (he : star e = e) :
      a * (b*c*star d) * e = a*b*c*star (e*d) := by rw [star_mul',he]; ring
  rw [e _ _ _ _ _ (thread_real hl hg _ _),orbit_signed hl hg,orbit_signed hl hg,signedKernel]
  simp only [star_div₀,star_mul',star_natCast]
  change _ = theta (eigenphase h false k.1) (eigenphase h true k.2) i.1 *
    V (eigenphase h false k.1) (eigenphase h true k.2) _ _ *
      star (theta (eigenphase h false k.1) (eigenphase h true k.2) j.1) / (t.side:ℂ)^2
  linear_combination (theta (eigenphase h false k.1) (eigenphase h true k.2) i.1 *
    V (eigenphase h false k.1) (eigenphase h true k.2) (branch i.2) (branch j.2) *
      star (theta (eigenphase h false k.1) (eigenphase h true k.2) j.1) / (t.side:ℂ)^2) *
    (anchor_phase h t.center k)

def gridEntry (L : ℕ) [NeZero L] (V : Effective.Symbol) (z : Momentum) (i j : Strip) :=
  2 * sampleAvg L (signedKernel V j i) z

theorem identify_entry (hl : Even t.side) (hg : nflux h = 0) (ht : t.flip = false)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    QuasiFree.tinted (t.align h) (QuasiFree.entry (occupation (matrix h x y κ)) t.pin) =
      gridEntry t.side (occupied x y κ) (twistPoint h) := by
  have hq := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl hg hx hy hk)
  funext i j
  rw [gridEntry,← signed_average hl hg ht,← occupied_on_grid hl hg hx hy hk,← hq.comp,
    Matrix.transpose_apply,QuasiFree.tinted,QuasiFree.entry]
  ring

end SpinLimit
end Kitaev
