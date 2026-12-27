module

public import Chiral.SignalScale

/-!
# Exchange amplitudes bounded by fractional powers of the field
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {ρ C a β η M e f σ τ : ℝ} {g : Triple → ℝ} {Q : Input} {X : Triple}

theorem Calibration.bounds (h : Calibration ρ g) (hw : Window ρ X) :
    1 ≤ g X ∧ g X ≤ 630 := by
  obtain ⟨hg,h₁,_⟩ := h.2.2.2.2.2.1 X hw
  have hh := abs_lt.mp ((hw 2).trans_le h.2.1)
  have hb : X 2^2 ≤ 4 := by nlinarith
  exact ⟨by linarith only [h₁,mul_le_mul_of_nonneg_left hb hg.le],
    (le_abs_self _).trans (h.coeff_bound hw)⟩

theorem Phase.rescale (h : Phase Q M e (C * σ)) (hc : 0 < C) (he : e ≤ f) :
    Phase Q M f σ := by
  obtain ⟨⟨hM,a,F,ha,hF,hb⟩,hp,x,y,m,B,hm,⟨h₁,h₂,⟨p,hp',hj⟩,h₃,h₄⟩,hr,hw⟩ := h
  refine ⟨⟨hM,a,F,ha,hF,?_⟩,hp,x,y,m,B,?_,⟨h₁,h₂,⟨p,hp',?_⟩,?_,h₄⟩,hr,hw⟩
  · filter_upwards [hb] with L hL
    intro h₀ hl
    exact ⟨(hL hl).1,(hL hl).2.1,(hL hl).2.2.trans he⟩
  · rw [mul_left_comm] at hm
    exact (mul_pos_iff_of_pos_left hc).mp hm
  · rw [mul_assoc] at hj
    exact (mul_pos_iff_of_pos_left hc).mp hj
  simpa only [mul_pos_iff_of_pos_left hc] using h₃

theorem field_only (hκ : Q.κ = 0) :
    signedMass g Q = g Q.axes * Coupled.product Q.field := by
  rw [signedMass,hκ,zero_div,zero_add,Input.field]
  unfold Coupled.product Coupled.normalize
  ring

theorem field_bound (hg : 1 ≤ g Q.axes ∧ g Q.axes ≤ 630)
    (hk : 0 < Q.energy) (hκ : Q.κ = 0) :
    |Coupled.product Q.field| ≤ |signedMass g Q| ∧ |signedMass g Q| ≤ 24 * Q.amp^3 := by
  rw [field_only hκ,abs_mul,abs_of_pos (zero_lt_one.trans_le hg.1)]
  exact ⟨le_mul_of_one_le_left (abs_nonneg _) hg.1,
    by linarith only [product_third hk,abs_nonneg (Coupled.product Q.field),
      mul_le_mul_of_nonneg_right hg.2 (abs_nonneg (Coupled.product Q.field))]⟩

theorem Phase.no_chirality (h : Phase Q (mixedMass g Q) e (signedMass g Q))
    (hk : 0 < Q.energy) (hg : 0 < g Q.axes) (hκ : Q.κ = 0) (he : e ≤ f) :
    Phase Q (magneticMass g Q) f (Coupled.product Q.h) := by
  have hm : mixedMass g Q = magneticMass g Q := by
    rw [mixedMass,signedMass,hκ,zero_div,zero_add,abs_div,abs_mul,abs_of_pos hg,
      abs_of_pos (pow_pos hk 3),magneticMass]
    field_simp
  have hs : signedMass g Q = (g Q.axes / Q.energy^3) * Coupled.product Q.h := by
    rw [signedMass,hκ,zero_div,zero_add,div_mul_eq_mul_div]
  rw [hm,hs] at h
  exact h.rescale (div_pos hg (pow_pos hk 3)) he

theorem exchange_size (hc : 0 ≤ C) (ha : a ≤ 1)
    (hk : 0 < Q.energy) (hκ : Q.κ = 0) (ht : 0 < Q.amp) (ht' : Q.amp ≤ 1)
    (hj : |Q.J| ≤ C*Q.energy*Q.amp^a) :
    Q.q ≤ (C+1)*Q.amp^a := by
  have hq : Q.amp ≤ Q.amp^a := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht' ha
  apply max_le
  · rw [div_le_iff₀ hk,add_mul,one_mul,add_mul]
    have hh : Q.amp*Q.energy = magSize Q.h := div_mul_cancel₀ _ hk.ne'
    linarith only [hj,hh,mul_le_mul_of_nonneg_right hq hk.le]
  rw [hκ,abs_zero,zero_div,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)]
  positivity

/-- For 3/4 < a ≤ 1 allow |J|/K ≤ C λ^a, with relative error
O(λ^(4a−3−η)). All conclusions use the same physical input and orientation. -/
theorem Mixed.exchange (h : Mixed ρ g) (hg : Calibration ρ g)
    (ha : 3/4 < a) (ha' : a ≤ 1) (hc : 0 ≤ C) (hb : 0 < β)
    (hη : 0 < η) (hη' : η < 4*a-3) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Window ρ Q.axes → Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
    β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp^a →
      Phase Q (magneticMass g Q) (A * Q.amp^(4*a-3-η)) (Coupled.product Q.h) := by
  have hap : 0 < a := by linarith
  have hcp : 0 < C+1 := by linarith
  have hr : 3 ≤ 3/a := (le_div_iff₀ hap).mpr (by linarith)
  let u := (4*a-3-η)/3
  have hu : 0 < u := by unfold u; linarith
  have hu' : u < 4/(3/a)-1 := by rw [div_div_eq_mul_div]; unfold u; linarith
  have h₀ := Real.rpow_pos_of_pos hcp (3/a)
  obtain ⟨A,δ,hA,hδ,hs⟩ := h _ _ _ (div_pos hb h₀) hr hu hu'
  have hlim : Tendsto (fun t : ℝ => (C+1)*t^a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hap.ne',mul_zero] using
      (right_zero.rpow_const (Or.inr hap.le)).const_mul (C+1)
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim.eventually_lt_const hδ)
  refine ⟨A * (24:ℝ)^u,min 1 d,by positivity,lt_min zero_lt_one hd,?_⟩
  intro Q hk hw hκ ht ht' hβ hj
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  have hq := exchange_size hc ha' hk hκ ht h₁.le hj
  have hz := field_bound (hg.bounds hw) hk hκ
  have hf : β/(C+1)^(3/a) * ((C+1)*Q.amp^a)^(3/a) ≤ |signedMass g Q| := by
    rw [Real.mul_rpow hcp.le (Real.rpow_pos_of_pos ht a).le,← mul_assoc,
      div_mul_cancel₀ _ h₀.ne',← Real.rpow_mul ht.le,show a*(3/a) = (↑(3:ℕ):ℝ) by
        norm_num; field_simp,Real.rpow_natCast]
    exact hβ.trans hz.1
  have hp := hs _ (mul_pos hcp (Real.rpow_pos_of_pos ht a)) (hh ⟨ht,h₂⟩) Q hk hw hq hf
  apply hp.no_chirality hk (zero_lt_one.trans_le (hg.bounds hw).1) hκ
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hz.2 hu.le) hA.le).trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 24) (pow_nonneg ht.le _),
    ← Real.rpow_natCast_mul ht.le,show (↑(3:ℕ):ℝ)*u = 4*a-3-η by unfold u; norm_num; ring,
    mul_assoc]

end Claim
end Kitaev
