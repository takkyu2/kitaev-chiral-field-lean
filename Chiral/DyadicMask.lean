module

public import Chiral.PolyTail
public import Chiral.ModeMask

/-!
# Polynomial tails for a one-sided smooth frequency plateau
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Real
open scoped MatrixOrder

open scoped ContDiff Topology
open Frequency Filter
variable {t x b : ℝ} {k m : ℕ}

theorem mask_smooth (ht : 0 < t) : ContDiff ℝ ∞ (mask t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have hh : ContDiff ℝ ∞ (fun x => 1 - low (2*t) x) :=
      contDiff_const.sub (peak.contDiff.comp (contDiff_id.div_const _))
    apply hh.contDiffAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_right (not_le.mpr hy)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (lt_of_le_of_lt (le_of_not_gt hx) ht)] with y hy
  exact mask_zero ht hy.le

def annulus (x : ℝ) := mask 1 x - mask 2 x

theorem band_compact {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, a ≤ |x| → f x = 0) :
    HasCompactSupport f := by
  apply (isCompact_Icc (a := -a) (b := a)).of_isClosed_subset (isClosed_tsupport f)
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact abs_le.mp (le_of_not_ge fun he => hx (h _ he))

theorem annulus_compact : HasCompactSupport annulus := by
  apply band_compact (a := 4)
  intro x hx
  unfold annulus
  rcases le_total x 0 with h|h
  · rw [mask_zero (by norm_num) (by linarith : x ≤ 1),
      mask_zero (by norm_num) (by linarith : x ≤ 2),sub_self]
  rw [abs_of_nonneg h] at hx
  rw [mask_one (by norm_num) (by linarith : 2*1 ≤ x),
    mask_one (by norm_num) (by linarith : 2*2 ≤ x),sub_self]

theorem scale_mask (ht : 0 < t) (s x : ℝ) : mask s (x/t) = mask (s*t) x := by
  simp only [mask,div_le_iff₀ ht,zero_mul,low]
  rw [show x/t/(2*s) = x/(2*(s*t)) by ring]

theorem annulus_eq (ht : 0 < t) :
    (fun x => annulus (x/t) + mask (2*t) x) = mask t := by
  funext u
  rw [annulus,scale_mask ht,scale_mask ht,one_mul,sub_add_cancel]

theorem double_cost (ht : 0 < t) (hm : 0 < m) (hb : 0 ≤ b) (hk : 0 < k) :
    b/(t*m)^k + (2*b)/(2*t*m)^k ≤ (2*b)/(t*m)^k := by
  have he : 2 ≤ (2:ℝ)^k := le_self_pow₀ (by norm_num) (by omega)
  rw [mul_assoc (2:ℝ) t,mul_pow (2:ℝ)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he hb]

theorem rapid_mask (hk : 0 < k) : RapidPoly k mask := by
  have hh : ContDiff ℝ ∞ annulus := (mask_smooth (show (0:ℝ) < 1 by norm_num)).sub
    (mask_smooth (show (0:ℝ) < 2 by norm_num))
  obtain ⟨b,hb,h⟩ := rapid_of_smooth hh annulus_compact k
  refine ⟨2*b,by positivity,fun t ht m hm hkm => ?_⟩
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (10/t) (by norm_num : (1:ℝ) < 2)
  have hu : 10 ≤ 2^l*t := ((div_lt_iff₀ ht).mp hl).le
  clear hl
  induction l generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hu
    exact Approx.zero (by positivity) fun x hx => mask_zero ht ((le_abs_self _).trans (hx.trans hu))
  | succ l ih =>
    have hl : 10 ≤ 2^l*(2*t) := by rwa [pow_succ,mul_assoc] at hu
    have he := ((h t ht m hm hkm).add (ih (2*t) (by positivity) hl)).mono
      (double_cost ht hm hb hk)
    rw [annulus_eq ht] at he
    exact he

end Shell
end Kitaev
