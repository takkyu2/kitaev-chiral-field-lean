module

public import Chiral.ConeMotion

/-!
# Lipschitz bound on both plane waves in an expanding box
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

theorem phase_product {α β : ℂ} (hz : ‖z‖ = 1) (hb : ‖β‖ = 1) :
    ‖z*w-α*β‖ ≤ ‖z-α‖ + ‖w-β‖ := by
  rw [show z*w-α*β = (z-α)*β+z*(w-β) by ring]
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,norm_mul,hz,hb,one_mul,mul_one]

theorem phase_power (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (phase_product (by rw [norm_pow,hz,one_pow]) hw).trans (add_le_add_left ih _)

theorem phase_integer (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (m : ℤ) :
    ‖z^m-w^m‖ ≤ m.natAbs*‖z-w‖ := by
  by_cases h : 0 ≤ m
  · have he := phase_power hz hw m.natAbs
    rwa [← zpow_natCast,← zpow_natCast,show (m.natAbs:ℤ) = m by omega] at he
  have ht {v : ℂ} (hv : ‖v‖ = 1) : v⁻¹ = star v := by
    have hn := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    exact mul_left_cancel₀ hn ((mul_inv_cancel₀ hn).trans (scalar_phase _ hv).symm)
  have he := phase_power ((norm_star _).trans hz) ((norm_star _).trans hw) m.natAbs
  rwa [← star_sub,norm_star,← ht hz,← ht hw,inv_pow,inv_pow,← zpow_natCast,← zpow_natCast,← _root_.zpow_neg,← _root_.zpow_neg,
    show -(m.natAbs:ℤ) = m by omega] at he

theorem tone_move (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b)
    (e : Bool) (ho : o ∈ box r) :
    ‖tone x y e o-tone a b e o‖ ≤ 40*((r:ℝ)+1)*stepSize x y a b := by
  obtain ⟨hp,hq⟩ := max_le_iff.mp ((mem_box _).mp ho)
  obtain ⟨hz,hw,_⟩ := Soft.apex_spec hx hy e
  obtain ⟨hz',hw',_⟩ := Soft.apex_spec ha hb e
  obtain ⟨hu,hv⟩ := apex_move hx hy ha hb e
  have he := step_nn x y a b
  rw [tone,tone,← star_sub,norm_star,theta,theta]
  apply (phase_product (by rw [norm_zpow,hz,_root_.one_zpow]) (by rw [norm_zpow,hw',_root_.one_zpow])).trans
  apply (add_le_add (phase_integer hz hz' _) (phase_integer hw hw' _)).trans
  apply (add_le_add (mul_le_mul (Nat.cast_le.mpr hp) hu (norm_nonneg _) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr hq) hv (norm_nonneg _) (by positivity))).trans
  linarith only [he]

theorem Sample.tone_change (s : Sample x y) (hx : Near x) (hy : Near y)
    (ha : Near a) (hb : Near b) (r : ℕ) (X : Obs s.t.side) (e l f h : Bool) :
    ‖s.formAt x y r X e l f h - s.formAt a b r X e l f h‖ ≤
    5120*((r:ℝ)+1)^5*stepSize x y a b*‖X‖ := by
  have hn := step_nn x y a b
  unfold Sample.formAt
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [show 5120*((r:ℝ)+1)^5*stepSize x y a b*‖X‖ =
    16*((r:ℝ)+1)^4*((40*((r:ℝ)+1)*stepSize x y a b+40*((r:ℝ)+1)*stepSize x y a b)*
    (4*‖X‖)) by ring]
  apply box_sum_bound (by positivity)
  intro o ho q hq
  rw [← sub_mul,norm_mul]
  apply mul_le_mul _ (s.jet_le _ _ X) (norm_nonneg _) (by positivity)
  exact (phase_product (tone_unit hx hy _ _) (tone_unit ha hb _ _)).trans
    (add_le_add (tone_move hx hy ha hb _ ho) (tone_move hx hy ha hb _ hq))

end PlaneSpin
end Kitaev
