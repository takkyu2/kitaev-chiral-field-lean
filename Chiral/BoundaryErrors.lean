module

public import Chiral.Subquartic

/-!
# Two errors controlled by the same near-fourth-order threshold
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

theorem orders (hd : 0 < d) (hu : d ≤ 1) :
    3 ≤ 4-d ∧ 0 < d/8 ∧ d/8 < 4/(4-d)-1 ∧ 0 < d/2 ∧ d/2 < 1 := by
  refine ⟨by linarith,by positivity,?_,by positivity,by linarith⟩
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by linarith : 0 < 4-d)]
  nlinarith

theorem error_limits (hd : 0 < d) (A C : ℝ) :
    ∀ᶠ q : ℝ in 𝓝[>] 0,
      q^d ≤ d ∧ A*q^(d/2) ≤ d ∧ C*(25*q^3)^(d/8) ≤ d := by
  have h₁ := (power_limit hd).eventually_lt_const hd
  have h₂ : Tendsto (fun q : ℝ => A*q^(d/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (power_limit (by positivity : 0 < d/2)).const_mul A
  have h₃ : Tendsto (fun q : ℝ => 25*q^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (right_limit.pow 3).const_mul 25
  have hd' : 0 < d/8 := by positivity
  have h₄ : Tendsto (fun q : ℝ => C*(25*q^3)^(d/8)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hd'.ne',mul_zero] using
      (h₃.rpow_const (Or.inr hd'.le)).const_mul C
  filter_upwards [h₁,h₂.eventually_lt_const hd,h₄.eventually_lt_const hd] with q ha hb hc
  exact ⟨ha.le,hb.le,hc.le⟩

theorem error_bound {K q : ℝ} (hq : 0 < q) (hK : 0 < K) (ha : A*q^(d/2) ≤ d) :
    A*K*q^((4:ℝ)-d/2) ≤ d*K*q^((4:ℝ)-d) := by
  rw [show (4:ℝ)-d/2 = d/2+(4-d) by ring,Real.rpow_add hq]
  calc
    _ = (A*q^(d/2))*K*q^((4:ℝ)-d) := by ring
    _ ≤ _ := by gcongr

end Claim.Boundary
end Kitaev
