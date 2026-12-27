module

public import Chiral.EntrancePrice
public import Chiral.PlanEstimate

/-!
# Simultaneous bounds for the microscopic inputs at the first scale
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal
open scoped MatrixOrder

open Topology
variable {N n l j k m : ℕ} {a b c d x y κ u v w : ℝ} {P : Plan} {M : Setting}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H R : Obs L} {V X Y : Cell L → Obs L}
variable {D : Frame (Space L)} {s : Cell L → ℝ}

namespace Plan

structure Entrance (P : Plan) (N n : ℕ) : Prop where
  base : Base N
  gate : slowFee n * P.amplitude N ≤ P.initial N
  anchor : anchorRate n * P.amplitude N^2 ≤ P.source N
  fourth : remFee n * P.amplitude N^4 ≤ P.gapError N
  move : P.aperture N ≤ P.source N
  tests : testFee (ballCut N ((N:ℝ)^2)) P.depthIn (anchorRate (P.depthIn+6))
    (P.amplitude N) (P.aperture N) (P.amplitude N^4) ≤ P.gapError N

variable (P)

theorem entrance (n : ℕ) : ∀ᶠ N : ℕ in atTop, Entrance P N n := by
  have hs : 0 ≤ slowFee n := mul_nonneg
    (Propagation.filterCost_nn patchV_nn cutEnergy_pos _ _ _) (by norm_num)
  filter_upwards [large_base,order_one hs,order_one (show 0 ≤ anchorRate n from abs_nonneg _),
    order_one (remFee_nn n),order_one (add_pos disturbCap_pos zero_lt_one).le,P.fee_test]
    with N h hg ha hr hm ht
  have hu := h.exact (-(P.A:ℤ))
  exact ⟨h,(hg.mul hu).weaken (by omega),(ha.mul (hu.pow 2)).weaken (by omega),
    (hr.mul (hu.pow 4)).weaken (by omega),(hm.mul (hu.pow 2)).weaken (by omega),ht⟩

theorem gate_energy (h : Base N) : P.energy N 0 ≤ 1/4000000 := by
  simpa only [Nat.cast_ofNat,energy] using (h.exact (P.cutoff 0)).small
    (by unfold cutoff; omega) (by decide : 0 < 4000000) (h.large_enough _ (by norm_num))

variable {P}

theorem Entrance.approach (h : Entrance P N n) (hw : WeakField M (P.amplitude N)) :
    |M.ax-M.x|+|M.ay-M.y|+|M.mass| < P.aperture N := by
  apply hw.shift_bound.trans_lt
  exact mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (P.amp_pos h.base) _)

theorem Entrance.shift (h : Entrance P N n) (hw : WeakField M (P.amplitude N)) :
    |M.x-M.ax|+|M.y-M.ay| ≤ P.source N := by
  rw [abs_sub_comm M.x,abs_sub_comm M.y]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((h.approach hw).le.trans h.move)

theorem Entrance.test (h : Entrance P N n) (hw : WeakField M (P.amplitude N))
    (hm : NearModel M.ax M.ay M.mass) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ (g : Gauge L) (R : Obs L),
    Slice g M.ax M.ay M.mass R → R ≠ 0 →
    ∀ D, Diagonalizes (exactH L M.ax M.ay M.mass) D →
    ∀ s : Cell L → ℝ, Slow s →
    Pass g M.x M.y R (ballCut N ((N:ℝ)^2)) (M.sourceCell D s) (P.gapError N) := by
  filter_upwards [hw.anchor_tests hm (P.aperture_pos h.base) (pow_pos (P.amp_pos h.base) 4)
    (h.approach hw) (ballCut N ((N:ℝ)^2)) P.depthIn] with L ht
  intro inst hl g R hp hn D hd s hs
  exact (ht hl g R hp hn D hd s hs).mono h.tests

end Plan

end Schedule
end Kitaev
