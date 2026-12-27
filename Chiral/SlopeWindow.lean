module

public import Chiral.IsotropicResponse

/-!
# A single open exchange window with uniform slack in both numerical bounds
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

def slope (g : Triple → ℝ) (X : Triple) := 4*nodeFactor X*g X

theorem Calibration.slope_limit (h : Calibration ρ g) :
    Tendsto (slope g) (𝓝 (1:Triple)) (𝓝 (isotropicSlope g)) := by
  have hw : Window ρ 1 := fun i => by simpa using h.1
  have hx : Tendsto (fun X : Triple => X) (𝓝 1) (𝓝 1) := tendsto_id
  have hs := node_family h.2.1 hw hx
  have hg := h.family hw hx (hw.eventually hx)
  have hv := (hs.const_mul 4).mul hg
  rw [h.2.2.2.2.1] at hv
  exact hv

/-- Both the cubic-coefficient interval and the tighter fourth-gap interval
remain valid on a single open window. The margin e tolerates relative errors. -/
theorem Calibration.tight (h : Calibration ρ g) :
    ∃ w e : ℝ, 0 < w ∧ w ≤ ρ ∧ 0 < e ∧ ∀ X, Window w X →
      611688/1000 < g X ∧ g X < 612266/1000 ∧
      ∀ y : ℝ, |y-slope g X| ≤ e * |slope g X| → 63578/10 < y ∧ y < 63628/10 := by
  have hx : Tendsto (fun X : Triple => X) (𝓝 1) (𝓝 1) := tendsto_id
  have hw : Window ρ 1 := fun i => by simpa using h.1
  have hg := h.family hw hx (hw.eventually hx)
  have hs := h.slope_limit
  obtain ⟨hp,hp'⟩ := h.isotropic
  obtain ⟨b,hb,hn⟩ := exists_between
    (lt_min (sub_pos.mpr hp) (sub_pos.mpr hp'))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hn
  have h₀ : 611688/1000 < g 1 := by linarith only [h.2.2.1]
  have h₁ : g 1 < 612266/1000 := by linarith only [h.2.2.2.1]
  have he : ∀ᶠ X : Triple in 𝓝 1,
      611688/1000 < g X ∧ g X < 612266/1000 ∧
      63578/10 + b < slope g X ∧ slope g X < 63628/10 - b :=
    (hg.eventually_const_lt h₀).and ((hg.eventually_lt_const h₁).and
      ((hs.eventually_const_lt (by linarith)).and (hs.eventually_lt_const (by linarith))))
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min d ρ,b/6400,lt_min hd h.1,min_le_right _ _,by positivity,?_⟩
  intro X hX
  have hdist : dist X 1 < d := by
    rw [dist_pi_lt_iff hd]
    intro i
    rw [Real.dist_eq]
    exact (hX i).trans_le (min_le_left _ _)
  obtain ⟨h₀',h₁',h₂,h₃⟩ := hh hdist
  refine ⟨h₀',h₁',?_⟩
  intro y hy
  have h₄ : |slope g X| ≤ 6400 := abs_le.mpr (by constructor <;> linarith only [h₂,h₃,hb])
  have h₅ := hy.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  constructor <;> linarith only [h₂,h₃,abs_le.mp h₅]

end Claim
end Kitaev
