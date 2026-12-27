module

public import Chiral.BareSize
public import Chiral.SmallDrive

/-!
# Converting the cancellation inequality into a uniform fourth-order budget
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

def allowance (c r : ℝ) := c⁻¹^((1:ℝ)/r)

theorem allowance_pos (hc : 0 < c) (r : ℝ) : 0 < allowance c r :=
  Real.rpow_pos_of_pos (inv_pos.mpr hc) _

theorem cancel_le (hc : 0 < c) (hr : 0 < r) (hq : 0 ≤ q) (hz : 0 ≤ z) (h : c*q^r ≤ z) :
    q ≤ allowance c r*z^((1:ℝ)/r) := by
  rw [allowance,← Real.mul_rpow (inv_nonneg.mpr hc.le) hz]
  have hh : q^r ≤ c⁻¹*z := (le_inv_mul_iff₀ hc).mpr h
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg hq _) hh (by positivity : (0:ℝ) ≤ 1/r)
  rw [← Real.rpow_mul hq,show r*(1/r)=1 by field_simp,Real.rpow_one] at ht
  exact ht

theorem cancel_fourth (hc : 0 < c) (hr : 0 < r) (he : τ < 4/r-1) (hq : 0 ≤ q)
    (hz : 0 < z) (hz₁ : z ≤ 1) (h : c*q^r ≤ z) :
    q^4 ≤ allowance c r^4 * z^τ * z := by
  apply (pow_le_pow_left₀ hq (cancel_le hc hr hq hz.le h) 4).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he' : ((1:ℝ)/r)*(↑(4:ℕ):ℝ) = 4/r := by norm_num; ring
  have hh : (τ+1) ≤ ((1:ℝ)/r)*↑(4:ℕ) := by rw [he']; linarith
  have ht := Real.rpow_le_rpow_of_exponent_ge hz hz₁ hh
  rw [Real.rpow_mul hz.le,Real.rpow_natCast,Real.rpow_add hz,Real.rpow_one] at ht
  exact ht

theorem small_power (ht : 0 < τ) (a : ℝ) (hd : 0 < d) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, a*z^τ ≤ d := by
  have hx : ContinuousAt (fun z : ℝ => a*z^τ) 0 := by
    exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr ht.le))
  have hh : (fun z : ℝ => a*z^τ) 0 < d := by simpa [Real.zero_rpow ht.ne']
  exact hx.continuousWithinAt.eventually (eventually_le_nhds hh)

theorem small_interval {p : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝[>] 0, p t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → p t := by
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨δ,hδ,fun _ ht hu => hh ⟨ht,hu⟩⟩

theorem small_from_z {p : ℝ → Prop} (h : ∀ᶠ z : ℝ in 𝓝[>] 0, p z) :
    ∀ᶠ q : ℝ in 𝓝 0, ∀ Q : Input, Range Q q → 0 < |Q.z| → p |Q.z| := by
  obtain ⟨δ,hδ,hh⟩ := small_interval h
  have ht : Continuous (fun q : ℝ => zCap*q^3) := by fun_prop
  have hm : zCap*(0:ℝ)^3 < δ := by simpa
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hm)] with q hq
  exact fun Q hQ hz => hh _ hz (hQ.z_bound.trans_lt hq)

end WeakSpin
end Kitaev
