module

public import Chiral.BoundaryReadout

/-!
# Behavior of the cancellation threshold under fixed changes of scale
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

variable {ε : ℝ → ℝ} {s j : ℝ}

theorem scale_right (hc : 0 < c) :
    Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero] using right_limit.const_mul c
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos hc ht

theorem Control.scaled (h : Control ε) (hr : r < 4) (hc : 0 < c) :
    Tendsto (fun t => threshold ε (c*t) / t^r) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((h.below hr).comp (scale_right hc)).mul_const (c^r)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  simp only [Function.comp_apply,Real.mul_rpow hc.le ht'.le]
  have hn := (Real.rpow_pos_of_pos hc r).ne'
  field_simp

theorem Control.small (h : Control ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, threshold ε (16*t) ≤ t^3 := by
  have hl := h.scaled (by norm_num : (↑(3:ℕ):ℝ) < 4) (by norm_num : (0:ℝ) < 16)
  simp only [Real.rpow_natCast] at hl
  filter_upwards [self_mem_nhdsWithin,hl.eventually_lt_const zero_lt_one] with t ht hu
  exact (div_lt_one (pow_pos ht 3)).mp hu |>.le

theorem Control.above (h : Control ε) :
    Tendsto (fun t : ℝ => (16*t)^4 / threshold ε (16*t)) (𝓝[>] 0) (𝓝 0) :=
  h.quartic.comp (scale_right (by norm_num : (0:ℝ) < 16))

end Claim.Boundary
end Kitaev
