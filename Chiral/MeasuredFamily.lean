module

public import Chiral.FamilyLimits
public import Chiral.Identification

/-!
# Fourth-gap asymptotics for exchange and field families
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


/-- The many-body fourth gap in units of the product of the three fields.
No unknown coefficient or auxiliary Hamiltonian enters the observable. -/
def scaledGap (Q : Input) (n : ℕ) :=
  fourthGap Q n * Q.energy^2 / |Coupled.product Q.h|

theorem FiniteBand.scaled {Q : Input} {e : ℝ}
    (h : FiniteBand Q (magneticMass g Q) e) :
    let a := 4 * nodeFactor Q.axes * g Q.axes
    ∀ᶠ n in atTop, |scaledGap Q n - a| ≤ e * |a| := by
  let a := 4 * nodeFactor Q.axes * g Q.axes
  have hm : magneticMass g Q = a * |Coupled.product Q.h| / Q.energy^2 := rfl
  have ha : a ≠ 0 := by
    intro h₀
    have := h.1
    rw [hm,h₀,zero_mul,zero_div] at this
    exact lt_irrefl _ this
  filter_upwards [h.estimate] with n hn
  have hb := mul_le_mul_of_nonneg_right hn (abs_nonneg a)
  rw [← abs_mul,sub_mul,one_mul,hm,div_div_eq_mul_div,div_mul_eq_mul_div,
      mul_comm (fourthGap Q n * _),mul_div_mul_left _ _ ha] at hb
  exact hb

/-- The common window is open for a varying exchange. -/
theorem Window.eventually {B : ι → Triple} (h : Window ρ X) (hx : Tendsto B l (𝓝 X)) :
    ∀ᶠ i in l, Window ρ (B i) := by
  apply eventually_all.mpr
  intro a
  exact (((tendsto_pi_nhds.mp hx a).sub_const 1).abs).eventually_lt_const (h a)

/-- The exchange, simultaneous Heisenberg perturbation, field and its direction
may all vary along the outer filter. Even sizes are taken along the inner filter. -/
theorem Magnetic.family (h : Magnetic ρ g) (hc : Calibration ρ g)
    (hC : 0 ≤ C) (hβ : 0 < β) (hw : Window ρ X)
    (hx : Tendsto (fun i => (Q i).axes) l (𝓝 X))
    (hsmall : Tendsto (fun i => (Q i).amp) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ (Q i).κ = 0 ∧
      0 < (Q i).amp ∧ β*(Q i).amp^3 ≤ |Coupled.product (Q i).field| ∧
      |(Q i).J| ≤ C*(Q i).energy*(Q i).amp) :
    Tendsto (fun w : ι × ℕ => scaledGap (Q w.1) w.2) (l.curry atTop)
      (𝓝 (4 * nodeFactor X * g X)) := by
  obtain ⟨A,δ,_,hδ,hfin⟩ := h C β (1/2) hC hβ (by norm_num) (by norm_num)
  have hs := node_family hc.2.1 hw hx
  have hg := hc.family hw hx (hw.eventually hx)
  apply limit_of_relative (F := fun i n => scaledGap (Q i) n)
    ((hs.const_mul 4).mul hg) (vanishing_power A (by norm_num : 0 < (1:ℝ)-1/2) hsmall)
  filter_upwards [hb,hw.eventually hx,hsmall.eventually_lt_const hδ] with i hi hw' hi'
  obtain ⟨hk,hκ,ha,hm,hj⟩ := hi
  exact (hfin (Q i) hk hw' hκ ha hi' hm hj).1.scaled

end Claim
end Kitaev
