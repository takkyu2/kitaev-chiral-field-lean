module

public import Chiral.ToneMotion
public import Chiral.ShellSum

/-!
# Uniform change of vacuum and both external waves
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

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

open Scale Propagation
variable {δ c v u' : ℝ}

theorem shell_change (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ 1)
    (hp : Slice g x y κ P) (hn : P ≠ 0)
    (ha : Near a) (hb : Near b) (hq : Slice g a b κ Q) (ho : Q ≠ 0)
    (hh : CellCost (6*stepSize x y a b) L)
    (hr : r < L/2) (hX : Local (p,false) r X) (e l f h : Bool) :
    ‖(sampleOf hL hl hm hp hn p false).formAt x y r X e l f h -
      (sampleOf hL hl hm hq ho p false).formAt a b r X e l f h‖ ≤
      10^20*stepSize x y a b*((r:ℝ)+1)^8*‖X‖ := by
  have hd := step_nn x y a b
  have he : shiftSize x y κ a b κ ≤ stepSize x y a b := by simp [shiftSize,stepSize]
  let s := sampleOf hL hl hm hp hn p false
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.formAt a b r X e l f h) _).trans
  apply (add_le_add (s.tone_change hx hy ha hb _ _ _ _ _ _)
    (form_shift hL hl hx hy hk hm hp hn ha hb hk hm hq ho hd he hh hr hX false e l f h)).trans
  change 5120*((r:ℝ)+1)^5*stepSize x y a b*‖X‖ + 16*10^18*((r:ℝ)+1)^8*stepSize x y a b*‖X‖ ≤ _
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp : 1 ≤ (r:ℝ)+1)
    (show 5 ≤ 8 by decide)) hd
  linarith only [hh,show 0 ≤ ((r:ℝ)+1)^8 * stepSize x y a b by positivity]

set_option maxHeartbeats 600000 in
theorem clip_change (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ 1)
    (hp : Slice g x y κ P) (hn : P ≠ 0)
    (ha : Near a) (hb : Near b) (hq : Slice g a b κ Q) (ho : Q ≠ 0)
    (hh : CellCost (6*stepSize x y a b) L)
    (hr : r < L/2) (hX : Envelope p 10 X d 1) (e l f h : Bool) :
    ‖(sampleOf hL hl hm hp hn p false).formAt x y r (Soft.clip p r X) e l f h -
      (sampleOf hL hl hm hq ho p false).formAt a b r (Soft.clip p r X) e l f h‖ ≤
      10^23*d*stepSize x y a b := by
  have hd := step_nn x y a b
  let s := sampleOf hL hl hm hp hn p false
  let t := sampleOf hL hl hm hq ho p false
  let F := fun (r : ℕ) (X : Obs L) => s.formAt x y r X e l f h-t.formAt a b r X e l f h
  have hu : ∀ n V W, F n (V-W) = F n V - F n W := by
    intro n V W
    exact (congrArg₂ (· - ·) (s.form_sub x y n V W e l f h)
      (t.form_sub a b n V W e l f h)).trans (sub_sub_sub_comm _ _ _ _)
  have hv : ∀ r, r+1 < L/2 → ∀ V, Local (p,false) r V → F r V = F (r+1) V := by
    intro r hr V hV
    exact congrArg₂ (· - ·) (s.form_support (Nat.le_succ _) hr hV _ _ _ _ _ _)
      (t.form_support (Nat.le_succ _) hr hV _ _ _ _ _ _)
  have hs := shell_sum F (by positivity : 0 ≤ 10^20*stepSize x y a b) hX hu hv
    (fun _ hr _ hz => shell_change hL hl hx hy hk hm hp hn ha hb hq ho hh hr hz e l f h) hr
  have hy := hX.nn
  apply hs.trans
  have hh := mul_le_mul_of_nonneg_left (growth_top r) (mul_nonneg hd hy)
  linarith only [hh,mul_nonneg hd hy]

end PlaneSpin
end Kitaev
