module

public import Chiral.SignalCone
public import Chiral.SignalPowers
public import Chiral.ExchangePower

/-!
# Chern orientation and gap calibration from two spin spectra
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

theorem Phase.orient {x M f : ℝ} (h : Phase Q M e z) (hx : 0 < x*z)
    (he : e ≤ f) : Phase Q M f x := by
  have hn : x ≠ 0 := left_ne_zero_of_mul hx.ne'
  have hc : 0 < z/x := div_pos_iff.mpr (mul_pos_iff.mp (by rwa [mul_comm]))
  exact Phase.rescale (by rwa [div_mul_cancel₀ _ hn]) hc he

theorem Mixed.spectroscopy (h : Mixed ρ g) (hg : Calibration ρ g) : Spectroscopy ρ g := by
  refine ⟨fun _ hη hη' => h.contrast_estimate hg hη hη',?_⟩
  intro c r τ hc hr ht he
  have hd : 0 < c/24 := by positivity
  obtain ⟨B,δ,hB,hδ,hf⟩ := h (c/24) r τ hd hr ht he
  obtain ⟨h₁,h₂⟩ := signal_exponent hr ht he
  obtain ⟨A,δ',hA,hδ',ha⟩ := h.contrast_estimate hg h₁ h₂
  let D := A/(c/24)^(1+τ)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨ε,hε,hs⟩ := small_errors hc hr ht A D
  refine ⟨2*(D+B),min δ (min δ' ε),by positivity,by positivity,?_⟩
  intro Q hk hw hq hq' hz
  simp only [lt_min_iff] at hq'
  obtain ⟨hδ₀,hδ₁,hδ₂⟩ := hq'
  have hh := ha Q hk hw hq hδ₁
  rw [sub_sub_cancel] at hh
  obtain ⟨hm,hn⟩ := hs Q.q hq hδ₂
  have hr' := hg.detect hk hw hq hc (r := r) (by
    filter_upwards [hh] with n h₀
    exact h₀.trans (by linarith only [mul_le_mul_of_nonneg_left hm hk.le])) hz
  have hp := hf Q.q hq hδ₀ Q hk hw le_rfl hr'
  have hx : D * |signedMass g Q|^τ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hg.cubic_bound hk hw)
      ht.le) hD.le).trans hn
  have hv := hp.1.compare hg hk hw hx (hh.mono fun _ h₀ =>
    h₀.trans (contrast_relative hg hk hw hq hd ht hA hr'))
  filter_upwards [hv] with n h₀
  refine ⟨h₀.1,h₀.2.trans_eq (by ring),hp.orient h₀.1 ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Claim
end Kitaev
