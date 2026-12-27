module

public import Chiral.SignalRecovery

/-!
# Ordered recovery of the microscopic cubic coefficient from two probes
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

/-- Both fields and the explicit three-spin term can vary. No lower bound on
the *net* mass, gap hypothesis on the original sample, or sign promise appears. -/
theorem Spectroscopy.extract {ι : Type} {l : Filter ι} {Q : ι → Input}
    (h : Spectroscopy ρ g) (hg : Calibration ρ g)
    (hc : 0 < c) (hr : 3 ≤ r) (hr' : r < 4)
    (hw : Window ρ X) (hx : Tendsto (fun i => (Q i).axes) l (𝓝 X))
    (hq : Tendsto (fun i => (Q i).q) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ 0 < (Q i).q ∧
      c*(Q i).q^r ≤ |Coupled.product (Q i).field|) :
    Tendsto (fun w : ι × ℕ => extracted (Q w.1) w.2) (l.curry atTop) (𝓝 (g X)) := by
  let η := (4-r)/2
  have hη : 0 < η := by unfold η; linarith
  have hη' : η < 1 := by unfold η; linarith
  obtain ⟨A,δ,hA,hδ,ha⟩ := h.1 η hη hη'
  have he := vanishing_power (A/c) hη hq
  have hg' := hg.family hw hx (hw.eventually hx)
  apply limit_of_relative (F := fun i n => extracted (Q i) n) hg' he
  filter_upwards [hb,hw.eventually hx,hq.eventually_lt_const hδ] with i hi hw' hi'
  obtain ⟨hk,hq',hb'⟩ := hi
  have hs := (hg.bounds hw').1
  filter_upwards [ha (Q i) hk hw' hq' hi'] with n hn
  rw [show 4-η = r+η by unfold η; ring] at hn
  exact (hg.recovery hk hw' hq' hc hA hb' hn).trans
    (le_mul_of_one_le_right (by positivity) (hs.trans (le_abs_self _)))

end Claim
end Kitaev
