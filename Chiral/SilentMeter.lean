module

public import Chiral.SilentOrbit
public import Chiral.SilentBlue

/-!
# The real arm probes and their compressed matrix elements
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

theorem derivative_bound {δ : Type} [Fintype δ] [DecidableEq δ] (A B V : Op δ) :
    ‖pairD A B V‖ ≤ ‖B‖*(‖A‖*‖V‖) := by
  have he : ‖evenD A V‖ ≤ ‖A‖*‖V‖ := by
    rw [evenD,norm_smul,norm_inv]
    norm_num
    linarith only [norm_sub_le (A*V) (V*A),norm_mul_le A V,norm_mul_le V A]
  rw [pairD,oddD,norm_smul,norm_inv]
  norm_num
  linarith only [norm_add_le (B*evenD A V) (evenD A V*B),norm_mul_le B (evenD A V),
    norm_mul_le (evenD A V) B,mul_le_mul_of_nonneg_left he (norm_nonneg B)]

namespace Orbit
variable (o : Orbit)

def pinWheel (c : Bool) := induce (rails o.g) o.silent (realLeg o.u true c)
def meter (X : Obs o.L) := readout o.Q (o.pinWheel false) (o.pinWheel true) X

theorem wheel_size (c : Bool) : ‖o.pinWheel c‖ ≤ 2*(o.L:ℝ)^2 := by
  have h := rail_legs o.guard.per
  rw [pinWheel,induce,attach,norm_smul,Complex.norm_I,one_mul]
  apply (norm_mul_le _ _).trans
  rw [norm_star,Matter.unit_norm (wave_unit h o.guard.center.2.1),one_mul,waveSum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Site o.L, (1:ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,Matter.unit_norm (h.unit _),mul_one]
      unfold realLeg pattern Wick.tone
      split_ifs <;> norm_num
    _ = _ := by simp [Site,Cell,ZMod.card]; ring

theorem meter_error (X Y : Obs o.L) :
    ‖o.meter X-o.meter Y‖ ≤ 4*(o.L:ℝ)^4*‖X-Y‖ := by
  have he : o.meter X-o.meter Y = o.meter (X-Y) := by
    rw [meter,meter,meter,readout,readout,readout,mul_sub,sub_mul,← mean_sub]
    congr 1
    simp only [pairD,even_sub,oddD,mul_sub,sub_mul,smul_sub,smul_add]
    abel
  rw [he,meter,readout]
  apply (norm_mean_le (average_state o.hq.1 o.hq.2.1) _).trans
  apply (derivative_bound _ _ _).trans
  apply le_trans (b := 2*(o.L:ℝ)^2*(2*(o.L:ℝ)^2*‖X-Y‖))
  · exact mul_le_mul (o.wheel_size _) (mul_le_mul (o.wheel_size _) (compress_norm o.hq.1 _)
      (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  exact le_of_eq (by ring)

theorem read_exact :
    Commute (o.pinWheel false) o.Q ∧ Commute (o.pinWheel true) o.Q ∧
      o.meter (spinPaths o.g (home o.L)) = (o.ratio:ℂ)*(3*Complex.I) := by
  obtain ⟨ha,hb,he,h⟩ := local_ratio o.large o.guard.even o.guard.flat o.guard.per
    o.hq o.guard.center (probe_drive o.u o.t false) (probe_drive o.u o.t true)
  rw [he] at h
  exact ⟨ha,hb,h⟩

def watches (X : Obs o.L) :=
  Commute X (watcher o.g o.silent (home o.L) (away o.L))

theorem read_pair {X : Obs o.L} (hc : o.watches X) :
    mark o.g o.u o.Q X false = 0 ∧
    mark o.g o.u o.Q X true = changeDet*(4*o.meter X) := by
  rw [mark_det o.guard.per,mark_det o.guard.per,o.guard.quiet o.pos hc,mul_zero]
  have hh := o.guard.read hc o.hq (probe_drive o.u o.t false).2.2.1
    (probe_drive o.u o.t true).2.2.1 o.read_exact.1 o.read_exact.2.1
  rw [hh]
  exact ⟨rfl,rfl⟩

end Orbit

end PlaneSpin
end Kitaev
