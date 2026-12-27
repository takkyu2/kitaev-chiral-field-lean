module

public import Chiral.DriveNormal
public import Chiral.EnterPlan

/-!
# Paying for the finite anchor test with a fixed amount of exponent slack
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

theorem order_one (ha : 0 ≤ a) : ∀ᶠ N : ℕ in atTop, Cost N a 1 := by
  filter_upwards [large_base,large_nat a] with N h hn
  exact ⟨h,ha,hn.trans h.self.le⟩

theorem comparison_nonneg (n : ℕ) : 0 ≤ compareFee n := by
  have h₁ := (compare₂ near_one near_one zeroWeak n).nn
  have h₂ := (compare₃ near_one near_one zeroWeak le_rfl n).nn
  simpa only [compareFee,one_pow,mul_one] using add_nonneg h₁ h₂

namespace Plan
variable (P : Plan)

def amplitude (N : ℕ) := power N (-(P.A:ℤ))
def aperture (N : ℕ) := (disturbCap+1)*P.amplitude N ^2
def depthIn := 2*P.A

theorem amp_pos (h : Base N) : 0 < P.amplitude N := h.positive _
theorem aperture_pos (h : Base N) : 0 < P.aperture N :=
  mul_pos (add_pos disturbCap_pos zero_lt_one) (pow_pos (P.amp_pos h) _)

theorem fee_test :
    ∀ᶠ N : ℕ in atTop,
      testFee (ballCut N ((N:ℝ)^2)) P.depthIn (anchorRate (P.depthIn+6))
        (P.amplitude N) (P.aperture N) (P.amplitude N^4) ≤ P.gapError N := by
  let m := P.depthIn
  let C := compareFee (m+6)
  let D := anchorRate (m+6)
  have hc : 0 ≤ C := comparison_nonneg _
  have hd : 0 ≤ D := abs_nonneg _
  filter_upwards [large_base,order_one hc,order_one (show 0 ≤ D+3*C by positivity),
    order_one (add_pos disturbCap_pos zero_lt_one).le] with N h hC hD hδ
  let r := ballCut N ((N:ℝ)^2)
  have hv := one_le_pow₀ h.one (n := 2)
  have hr : Cost N ((r:ℝ)+1) 4 :=
    ⟨h,by positivity,(wide_le h.nat hv).2.trans
      (((h.fixed (a := 3) (by norm_num) (by norm_num)).mul
        (h.self.mul (h.self.pow 2))).weaken (by decide))⟩
  have he : power N 1 ≤ (r:ℝ)+1 := by
    rw [power,zpow_one]
    exact ((le_mul_of_one_le_right h.pos.le hv).trans (Nat.le_ceil _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have ha : Cost N (P.amplitude N) (-(P.A:ℤ)) := h.exact _
  have hw := (((h.fixed (a := 16*10^18) (by norm_num) (by norm_num)).mul
    (hr.pow 8)).mul (hδ.mul (ha.pow 2))).mul (hC.mul (ha.pow 2))
  have hh := ((h.fixed (a := 4096) (by norm_num) (by norm_num)).mul (hD.mul (ha.pow 2)))
  have ht : Cost N (allowance ((D+3*C)*P.amplitude N^2) m r)
      ((1+(1+ -(P.A:ℤ)*2))-1*(m+1)) := by
    refine ⟨h,div_nonneg hh.nn (by positivity),?_⟩
    rw [allowance]
    apply (div_le_div_of_nonneg_left hh.nn (pow_pos (h.positive 1) _)
      (pow_le_pow_left₀ (h.positive _).le he (m+1))).trans
    exact (hh.div_pow 1 (m+1)).weaken (by push_cast; omega)
  have hz := (h.fixed (a := 3) (by norm_num) (by norm_num)).mul (ha.pow 4)
  apply ((hw.add ht).add hz).weaken
  unfold m depthIn
  omega

end Plan

end Schedule
end Kitaev
