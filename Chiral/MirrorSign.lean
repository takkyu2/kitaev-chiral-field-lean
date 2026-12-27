module

public import Chiral.MirrorTwins

/-!
# Orientation at fixed positive three-spin bias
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

/-- With no three-spin term the field product supplies a lower bound on the
contrast scale. Both probes in the sign test have the same positive coefficient. -/
theorem Spectroscopy.sign_at_bias (h : Spectroscopy ρ g) (hg : Calibration ρ g)
    {C β : ℝ} (hc : 0 ≤ C) (hb : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes →
      Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
      β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp →
      ∀ᶠ n : ℕ in atTop,
        0 < (fourthGap (bias Q 27) n - fourthGap (bias (mirror Q) 27) n)*Coupled.product Q.h := by
  have hd : 0 < C+1 := by linarith
  obtain ⟨_,δ,_,hδ,hf⟩ := h.2 (β/(C+1)^3) 3 (1/6) (by positivity)
    le_rfl (by norm_num) (by norm_num)
  refine ⟨min 1 (δ/(C+1)),by positivity,?_⟩
  intro Q hk hw hκ ha ha' hβ hj
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha'
  have hq : 0 < Q.q := ha.trans_le
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg Q.J)) hk.le).trans
      (le_max_left _ _))
  have hq' : Q.q ≤ (C+1)*Q.amp := by
    simpa using exchange_size hc (le_refl 1) hk hκ ha h₁.le (by simpa using hj)
  have hd' : Q.q < δ := hq'.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hd).mp h₂)
  have ht : β/(C+1)^3 * Q.q^(3:ℝ) ≤ |signedMass g Q| := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    apply le_trans _ (hβ.trans (field_bound (hg.bounds hw) hk hκ).1)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' 3) (by positivity)).trans_eq ?_
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos hd 3).ne']
  have hu : 0 < g Q.axes/Q.energy^3 :=
    div_pos (zero_lt_one.trans_le (hg.bounds hw).1) (pow_pos hk 3)
  filter_upwards [hf Q hk hw hq hd' (Or.inl ht)] with n h₀
  have hz := h₀.1
  have hm : signedMass g Q = g Q.axes/Q.energy^3 * Coupled.product Q.h := by
    rw [signedMass,hκ,zero_div,zero_add,div_mul_eq_mul_div]
  rw [hm,mul_left_comm] at hz
  have hv := (mul_pos_iff_of_pos_left hu).mp hz
  rw [mirror_bias,mirror_gap]
  rw [contrast] at hv
  linarith only [hv]

end Claim
end Kitaev
