module

public import Chiral.MainStatement

/-!
# Moving anisotropy and the order of the two limits
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {ι : Type} {l : Filter ι} {Q : ι → Input} {X : Triple} {g : Triple → ℝ}
variable {ρ A C β c r τ : ℝ}


theorem Window.pos (hw : Window ρ X) (hρ : ρ ≤ 1/80) (i : Axis) : 0 < X i := by
  linarith only [hρ,(abs_lt.mp (hw i)).1]

theorem node_family {B : ι → Triple} (hρ : ρ ≤ 1/80) (hw : Window ρ X)
    (hx : Tendsto B l (𝓝 X)) :
    Tendsto (fun i => nodeFactor (B i)) l (𝓝 (nodeFactor X)) := by
  have hi := tendsto_pi_nhds.mp hx
  have hr (a : Axis) : Tendsto (fun i => ratio (B i) a) l (𝓝 (ratio X a)) :=
    (hi a).div (hi 2) (hw.pos hρ 2).ne'
  have hp (a : Axis) : 0 < ratio X a := div_pos (hw.pos hρ a) (hw.pos hρ 2)
  have hw' : Tendsto (fun i => weight (ratio (B i) 0) (ratio (B i) 1)) l
      (𝓝 (weight (ratio X 0) (ratio X 1))) :=
    (((hr 0).add (hr 1)).add_const 1).div (hr 1) (hp 1).ne'
  have hc : Tendsto (fun i => Bloch.center (ratio (B i) 0) (ratio (B i) 1)) l
      (𝓝 (Bloch.center (ratio X 0) (ratio X 1))) :=
    ((((hr 1).pow 2).sub ((hr 0).pow 2)).sub_const 1).div ((hr 0).const_mul 2)
      (mul_pos two_pos (hp 0)).ne'
  exact hw'.mul (((hc.pow 2).const_sub 1).sqrt)

theorem Calibration.family (h : Calibration ρ g) (hw : Window ρ X)
    {B : ι → Triple} (hx : Tendsto B l (𝓝 X)) (hb : ∀ᶠ i in l, Window ρ (B i)) :
    Tendsto (fun i => g (B i)) l (𝓝 (g X)) := by
  obtain ⟨D,_,hd⟩ := h.2.2.2.2.2.2
  have ht : Tendsto (fun i => D * dist (B i) X) l (𝓝 0) := by
    simpa using (hx.dist (tendsto_const_nhds (x := X))).const_mul D
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hb,ht.eventually_lt_const hε] with i hi hh
  rw [Real.dist_eq]
  exact (hd _ _ hi hw).trans_lt hh

/-- The side threshold may depend on the physical parameters, never conversely. -/
theorem limit_of_relative {F : ι → ℕ → ℝ} {u e : ι → ℝ} {a : ℝ}
    (ht : Tendsto u l (𝓝 a)) (he : Tendsto e l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ᶠ n : ℕ in atTop, |F i n-u i| ≤ e i*|u i|) :
    Tendsto (fun w : ι × ℕ => F w.1 w.2) (l.curry atTop) (𝓝 a) := by
  have h₁ : Tendsto (fun i => e i*|u i| + dist (u i) a) l (𝓝 0) := by
    simpa using (he.mul ht.abs).add (ht.dist (tendsto_const_nhds (x := a)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [hb,h₁.eventually_lt_const hε] with i hi hε'
  filter_upwards [hi] with n hn
  rw [← Real.dist_eq] at hn
  exact (dist_triangle _ (u i) a).trans_lt ((add_le_add_left hn _).trans_lt hε')

theorem vanishing_power {u : ι → ℝ} (A : ℝ) (ht : 0 < τ)
    (hu : Tendsto u l (𝓝 0)) : Tendsto (fun i => A * u i ^ τ) l (𝓝 0) := by
  simpa only [Real.zero_rpow ht.ne',mul_zero] using (hu.rpow_const (Or.inr ht.le)).const_mul A

end Claim
end Kitaev
