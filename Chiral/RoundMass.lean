module

public import Chiral.ChoosePlan
public import Chiral.FullDrive

/-!
# Integer scale selected by the leading mass independently of the volume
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
variable {r τ η z q : ℝ}

namespace Plan
variable (P)

theorem weak_scale (h : Base N) : 36*P.amplitude N ≤ 1 := by
  apply ((h.fixed (a := 36) (by norm_num) (by norm_num)).mul
    (h.exact (-(P.A:ℤ)))).unit
  have := P.strong
  have := P.target
  omega

theorem rpow_decay (hw : 0 < w) (hle : w ≤ v) (n : ℕ) :
    v ^ (-(n:ℝ)) ≤ w ^ (-(n:ℝ)) := by
  rw [Real.rpow_neg (hw.le.trans hle),Real.rpow_neg hw.le]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le hle
    (Nat.cast_nonneg n))

def factor := 8*((P.last:ℝ)+2)

theorem round_gap (h : Base N) (hz : 0 < z) (hN : z ^ (-(1:ℝ)/P.R) ≤ N) :
    16*P.g N ≤ z := by
  have hr := P.R_pos
  have hw := Real.rpow_pos_of_pos hz (-(1:ℝ)/P.R)
  have hh := rpow_decay hw hN P.R
  rw [← Real.rpow_mul hz.le, show -(1:ℝ)/P.R*(-(P.R:ℝ)) = 1 by field_simp,
    Real.rpow_one,Real.rpow_neg_natCast] at hh
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [h.large] : (16:ℝ) ≤ N)
    (P.gpos h).le) ?_
  have heq : (N:ℝ) * P.g N = power N (-(P.R:ℤ)) := by
    change (N:ℝ) * power N (-((P.R:ℤ)+1)) = _
    have h₁ : power N 1 = N := by simp [power]
    calc
      _ = power N 1 * power N (-((P.R:ℤ)+1)) := by rw [h₁]
      _ = _ := by rw [← h.add]; congr 1; omega
  rw [heq]
  exact hh

theorem round_accuracy (hz : 0 < z) (hz₁ : z ≤ 1) (ht : τ*P.R ≤ P.T)
    (hN : z ^ (-(1:ℝ)/P.R) ≤ N) :
    P.accuracy N ≤ P.factor * z^τ := by
  have hr := P.R_pos
  have hv := rpow_decay (Real.rpow_pos_of_pos hz _) hN P.T
  rw [← Real.rpow_mul hz.le,Real.rpow_neg_natCast] at hv
  have he : τ ≤ -(1:ℝ)/P.R * (-(P.T:ℝ)) := by
    rw [show -(1:ℝ)/P.R * (-(P.T:ℝ)) = P.T/(P.R:ℝ) by ring]
    exact (le_div_iff₀ hr).mpr ht
  have hb : P.b N ≤ z^τ := hv.trans (Real.rpow_le_rpow_of_exponent_ge hz hz₁ he)
  unfold accuracy factor
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem round_amplitude (hz : 0 < z) (hN : (N:ℝ) ≤ 2*z ^ (-(1:ℝ)/P.R)) (h : Base N)
    (hc : c*2^P.A ≤ z^((P.A:ℝ)/P.R-1/r)) :
    c*z^((1:ℝ)/r) ≤ P.amplitude N := by
  have hr := P.R_pos
  have hv := rpow_decay h.pos hN P.A
  rw [Real.rpow_neg_natCast (N:ℝ)] at hv
  unfold amplitude power
  apply le_trans _ hv
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hz.le _),
    ← Real.rpow_mul hz.le,show -(1:ℝ)/P.R * (-(P.A:ℝ)) = P.A/(P.R:ℝ) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,← div_eq_inv_mul]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^P.A)]
  have hh := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hz.le (1/r))
  rw [← Real.rpow_add hz,sub_add_cancel] at hh
  exact le_trans (le_of_eq (by ring)) hh

theorem round (ha : (P.A:ℝ) < P.R/r) (ht : τ*P.R ≤ P.T)
    {f : ℕ → Prop} (hf : ∀ᶠ N : ℕ in atTop, f N) (c : ℝ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∃ N : ℕ, f N ∧ Base N ∧ 16*P.g N ≤ z ∧
      P.accuracy N ≤ P.factor*z^τ ∧ c*z^((1:ℝ)/r) ≤ P.amplitude N := by
  have hr := P.R_pos
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hf.and large_base)
  have he : (P.A:ℝ)/P.R-1/r < 0 := by
    rw [sub_neg,div_lt_iff₀ hr]
    exact ha.trans_eq (by ring)
  have hh := tendsto_rpow_neg_nhdsGT_zero (show -(1:ℝ)/P.R < 0 from
    div_neg_of_neg_of_pos (by norm_num) hr)
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
      nhdsWithin_le_nhds,hh.eventually (eventually_ge_atTop 1),
      hh.eventually (eventually_ge_atTop (n:ℝ)),
      (tendsto_rpow_neg_nhdsGT_zero he).eventually (eventually_ge_atTop (c*2^P.A))]
    with z hz hz₁ hw hw' hc
  change 0 < z at hz
  let w := z ^ (-(1:ℝ)/P.R)
  change 1 ≤ w at hw
  have hn' : (n:ℝ) ≤ ↑⌈w⌉₊ := le_trans hw' (Nat.le_ceil _)
  obtain ⟨hF,h⟩ := hn ⌈w⌉₊ (by exact_mod_cast hn')
  exact ⟨_,hF,h,P.round_gap h hz (Nat.le_ceil _),P.round_accuracy hz hz₁ ht (Nat.le_ceil _),
    P.round_amplitude hz (by change (↑⌈w⌉₊:ℝ) ≤ 2*w; linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hw),hw]) h hc⟩

end Plan

end Schedule
end Kitaev
