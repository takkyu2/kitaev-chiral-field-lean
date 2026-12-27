module

public import Chiral.Identification

/-!
# The two chiralities on opposite sides of cubic cancellation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {ρ r τ t s : ℝ} {g : Triple → ℝ} {X : Triple}

/-- Exchange J and the three field components are t. Both signs use a negative
three-spin coupling, differing only in the higher-order term. -/
def tuned (g : Triple → ℝ) (X : Triple) (r t s : ℝ) : Input :=
  diagonalField X t (-g X * t^3 + s * t^r)

theorem tuned_mass (hX : energyUnit X = 1) (g : Triple → ℝ) (r t s : ℝ) :
    signedMass g (tuned g X r t s) = s * t^r := by
  rw [signedMass,show (tuned g X r t s).energy = 1 from hX,tuned,
    diagonal_axes hX,diagonal_product]
  simp only [diagonalField]
  ring

theorem power_three (ht : 0 < t) (r : ℝ) : t^r = t^(r-3) * t^3 := by
  calc
    _ = t^(r-3 + (↑(3:ℕ):ℝ)) := by norm_num
    _ = _ := by rw [Real.rpow_add ht,Real.rpow_natCast]

theorem tuned_negative (ht : 0 < t) (hs : |s| = 1) (hm : t^(r-3) < g X) :
    (tuned g X r t s).κ < 0 := by
  have hb := mul_le_mul_of_nonneg_right ((le_abs_self s).trans_eq hs)
    (Real.rpow_pos_of_pos ht (r-3)).le
  change -g X * t^3 + s * t^r < 0
  rw [power_three ht r,← mul_assoc,← add_mul]
  exact mul_neg_of_neg_of_pos (by linarith only [hb,hm]) (pow_pos ht _)

theorem tuned_bound (hX : energyUnit X = 1) (hg : 0 < g X) (hr : 3 ≤ r)
    (ht : 0 < t) (ht' : t < 1) (hs : |s| = 1) :
    (tuned g X r t s).q ≤ (g X+4)*t := by
  have hC : 4 < g X+4 := by linarith
  have h₃ : g X+1 ≤ (g X+4)^3 := by
    have ha := one_le_pow₀ (by linarith : 1 ≤ g X+4) (n := 2)
    nlinarith only [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ g X+4)]
  have hb : t^r ≤ t^3 := by
    have hu := Real.rpow_le_rpow_of_exponent_ge ht ht'.le hr
    norm_num at hu
    exact hu
  have hm : |(tuned g X r t s).κ| ≤ ((g X+4)*t)^3 := by
    change |-g X * t^3 + s * t^r| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg,hs,abs_of_pos hg,abs_of_pos (pow_pos ht 3),
      abs_of_pos (Real.rpow_pos_of_pos ht _),mul_pow]
    linarith only [hb,mul_le_mul_of_nonneg_right h₃ (pow_pos ht 3).le]
  rw [Input.q,show (tuned g X r t s).energy = 1 from hX,div_one,div_one]
  refine max_le ?_ ?_
  · rw [tuned,diagonal_size X ht]
    change |t| + 3*t ≤ (g X+4)*t
    rw [abs_of_pos ht]
    linarith only [mul_lt_mul_of_pos_right hC ht]
  apply (Real.rpow_le_rpow (abs_nonneg _) hm (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (g X+4)*t)]
  norm_num

/-- The explicit coupling opposes the cubic response and is nonzero on both branches.
The same constants and the same small-t interval work on both sides. -/
theorem Mixed.both (h : Mixed ρ g) (hX : energyUnit X = 1) (hw : Window ρ X)
    (hg : 0 < g X) (hr : 3 < r) (hτ : 0 < τ) (hτ' : τ < 4/r-1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, |s| = 1 →
      let Q := tuned g X r t s
      Q.J = t ∧ Q.h = t • (1:Triple) ∧ Q.κ < 0 ∧ signedMass g Q = s*t^r ∧
      Phase Q (4*t^r*nodeFactor X) (A*(t^r)^τ) (s*t^r) := by
  have hp : 0 < g X+4 := by positivity
  have hc : 0 < ((g X+4)^r)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hp r)
  obtain ⟨A,δ,hA,hδ,hh⟩ := h _ _ _ hc hr.le hτ hτ'
  have ha : Tendsto (fun t : ℝ => (g X+4)*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_zero.const_mul (g X+4)
  have hb : Tendsto (fun t : ℝ => t^(r-3)) (𝓝[>] 0) (𝓝 0) := by
    have hu := sub_pos.mpr hr
    simpa only [Real.zero_rpow hu.ne'] using right_zero.rpow_const (Or.inr hu.le)
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,right_zero.eventually_lt_const zero_lt_one,
    ha.eventually_lt_const hδ,hb.eventually_lt_const hg] with t ht ht' hδt hmt
  change 0 < t at ht
  intro s hs
  have hq := tuned_bound hX hg hr.le ht ht' hs
  have hz := tuned_mass hX g r t s
  have hk : (tuned g X r t s).energy = 1 := hX
  have hx : (tuned g X r t s).axes = X := diagonal_axes hX
  have he : |signedMass g (tuned g X r t s)| = t^r := by
    rw [hz,abs_mul,hs,abs_of_pos (Real.rpow_pos_of_pos ht r),one_mul]
  have hd := hh _ (mul_pos hp ht) hδt _ (by rw [hk]; norm_num) (by rwa [hx]) hq
    (by rw [he,Real.mul_rpow hp.le ht.le,← mul_assoc,inv_mul_cancel₀
      (Real.rpow_pos_of_pos hp _).ne',one_mul])
  rw [mixedMass,he,hz,hk,hx,one_mul] at hd
  exact ⟨rfl,rfl,tuned_negative ht hs hmt,hz,hd⟩

end Claim
end Kitaev
