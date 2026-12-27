module

public import Chiral.MeasuredFamily
public import Chiral.ExchangePower

/-!
# Fourth-gap asymptotics for families with an explicit three-spin term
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

def signedScale (g : Triple → ℝ) (Q : Input) (n : ℕ) :=
  fourthGap Q n / (Q.energy * |signedMass g Q|)

theorem FiniteBand.signed {Q : Input} {e : ℝ} (h : FiniteBand Q (mixedMass g Q) e) :
    ∀ᶠ n in atTop, |signedScale g Q n - 4*nodeFactor Q.axes| ≤ e * |4*nodeFactor Q.axes| := by
  have hm : mixedMass g Q = Q.energy * |signedMass g Q| * (4*nodeFactor Q.axes) := by
    unfold mixedMass
    ring
  have ha : 4*nodeFactor Q.axes ≠ 0 := by
    intro h₀
    have := h.1
    rw [hm,h₀,mul_zero] at this
    exact lt_irrefl _ this
  filter_upwards [h.estimate] with n hn
  have hb := mul_le_mul_of_nonneg_right hn (abs_nonneg (4*nodeFactor Q.axes))
  rw [← abs_mul,sub_mul,one_mul,hm,← div_div,div_mul_cancel₀ _ ha] at hb
  exact hb

/-- At a near cancellation the limiting normalization uses the net mass,
including both its explicit and induced contributions. -/
theorem Mixed.family (h : Mixed ρ g) (hg : Calibration ρ g)
    (hc : 0 < c) (hr : 3 ≤ r) (hr' : r < 4) (hw : Window ρ X)
    (hx : Tendsto (fun i => (Q i).axes) l (𝓝 X))
    (hq : Tendsto (fun i => (Q i).q) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ 0 < (Q i).q ∧
      c*(Q i).q^r ≤ |signedMass g (Q i)|) :
    Tendsto (fun w : ι × ℕ => signedScale g (Q w.1) w.2) (l.curry atTop)
      (𝓝 (4 * nodeFactor X)) := by
  have hr₀ : 0 < 4/r-1 := by
    rw [sub_pos,lt_div_iff₀ (by linarith : 0 < r),one_mul]
    exact hr'
  have ht := half_pos hr₀
  obtain ⟨A,δ,_,hδ,hf⟩ := h c r _ hc hr ht (half_lt_self hr₀)
  have hu : Tendsto (fun i => (25:ℝ)*(Q i).q^3) l (𝓝 0) := by
    simpa using (hq.pow 3).const_mul 25
  have hz : Tendsto (fun i => |signedMass g (Q i)|) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hb,hw.eventually hx,hu.eventually_lt_const hε] with i hi hi' he
    rw [Real.dist_eq,sub_zero,abs_abs]
    exact (hg.cubic_bound hi.1 hi').trans_lt he
  apply limit_of_relative (F := fun i n => signedScale g (Q i) n)
    ((node_family hg.2.1 hw hx).const_mul 4) (vanishing_power A ht hz)
  filter_upwards [hb,hw.eventually hx,hq.eventually_lt_const hδ] with i hi hi' he
  exact (hf _ hi.2.1 he _ hi.1 hi' le_rfl hi.2.2).1.signed

end Claim
end Kitaev
