module

public import Chiral.FieldTheorem
public import Chiral.SpokeMass
public import Chiral.BothSigns
public import Chiral.MixedFamily
public import Chiral.IsotropicResponse
public import Chiral.SlowTheorem
public import Chiral.TriadPhase
public import Chiral.SignalLimit
public import Chiral.SignalReadout
public import Chiral.MirrorSign
public import Chiral.AxisMass
public import Chiral.SlopeBand
public import Chiral.MomentumBound
public import Chiral.BoundaryResults
public import Chiral.CompactField

/-!
# The microscopic weak-field chiral phase
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter
open scoped MatrixOrder

open WeakSpin Bloch

theorem calibrate : Calibration radius cubic := by
  refine ⟨radius_pos,min_le_left _ _,spoke_unit.1,spoke_unit.2,?_,?_,
    coeffLip,coeffLip_pos,fun _ _ hx hy => cubic_lipschitz hx hy⟩
  · have hu : ratio 1 0 = 1 := by simp [ratio]
    have hv : ratio 1 1 = 1 := by simp [ratio]
    rw [nodeFactor,hu,hv,strength_iso]
    ring
  intro X hX
  have h : Around X := hX
  have hx := h.cube.near 0
  have hy := h.cube.near 1
  refine ⟨h.positive,h.spoke.1,h.spoke.2,h.cube.node.1,h.cube.node.2,_,_,
    norm_node hx hy,?_,node_zero hx hy,?_⟩
  · rw [norm_star]; exact norm_node hy hx
  rw [S_node hx hy]
  exact abs_of_nonneg (le_trans zero_le_one h.cube.node.1)

theorem combined : Mixed radius cubic := by
  intro c r τ hc hr ht he
  obtain ⟨A,δ,hA,hδ,hh⟩ := field_theorem hc hr ht he
  refine ⟨A,δ,hA,hδ,?_⟩
  intro q hq hq' Q hk hx hb hz
  have hu : signedMass cubic Q = Q.z := Q.bare_formula.symm
  rw [hu] at hz
  rw [mixedMass,hu]
  exact hh q hq hq' Q hk hx hb hz

theorem phase_from_field {Q : Input} {e : ℝ} (h : MagneticPhase Q e) :
    Phase Q (magneticMass cubic Q) e (Coupled.product Q.h) := by
  rw [magneticMass,← h.2.1]
  exact ⟨h.1,h.2.2.2⟩

theorem uniform : Magnetic radius cubic := by
  intro C β η hC hβ hη hη'
  obtain ⟨A,δ,hA,hδ,hh⟩ := magnetic_theorem hC hβ hη hη'
  exact ⟨A,δ,hA,hδ,fun Q hk hx hκ ha hq hb hj =>
    phase_from_field (hh Q ⟨hk,hx,hκ,ha,hb,hj⟩ hq)⟩

theorem fixed : Directions radius cubic := by
  intro C η v hC hv hη hη'
  obtain ⟨A,δ,hA,hδ,hh⟩ := direction_theorem hC hv hη hη'
  exact ⟨A,δ,hA,hδ,fun Q hk hx hκ t ht hh' hj hq =>
    phase_from_field (hh Q hk hx hκ t ht hh' hj hq)⟩

/-- The same coefficient and window apply to both microscopic probes. -/
theorem spectroscopy : Spectroscopy radius cubic := combined.spectroscopy calibrate

end Claim

/-- Theorem I and its mixed-mass extension, in the Pauli convention. -/
theorem theorem_I : Claim.TheoremI :=
  ⟨WeakSpin.radius,WeakSpin.cubic,Claim.calibrate,Claim.combined,Claim.uniform,Claim.fixed,
    Claim.spectroscopy⟩

namespace Claim
open Filter Topology WeakSpin

/-- The physical fourth gap determines the calibrated coefficient. -/
theorem observed_limit {X : Triple} (hw : Window radius X) (hX : energyUnit X = 1) :
    Tendsto (observed X) ordered (𝓝 (cubic X)) :=
  fixed.identify hw hX

theorem unique_coefficient {ρ : ℝ} {g : Triple → ℝ} {X : Triple}
    (hd : Directions ρ g) (hw : Window ρ X) (hw' : Window radius X)
    (hX : energyUnit X = 1) : g X = cubic X :=
  hd.unique fixed hw hw' hX

/-- A single family of anisotropic exchanges realizes both signs of the mass. -/
theorem opposite_signs {X : Triple} {r τ : ℝ} (hw : Window radius X) (hX : energyUnit X = 1)
    (hr : 3 < r) (hτ : 0 < τ) (hτ' : τ < 4/r-1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, |s| = 1 →
      let Q := tuned cubic X r t s
      Q.J = t ∧ Q.h = t • (1:Triple) ∧ Q.κ < 0 ∧ signedMass cubic Q = s*t^r ∧
      Phase Q (4*t^r*nodeFactor X) (A*(t^r)^τ) (s*t^r) :=
  combined.both hX hw (calibrate.2.2.2.2.2.1 X hw).1 hr hτ hτ'

/-- Fractional powers interpolate between the stated linear exchange and the
three-quarter threshold. -/
theorem larger_exchange {a C β η : ℝ} (ha : 3/4 < a) (ha' : a ≤ 1)
    (hc : 0 ≤ C) (hb : 0 < β) (hη : 0 < η) (hη' : η < 4*a-3) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Window radius Q.axes → Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
    β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp^a →
      Phase Q (magneticMass cubic Q) (A * Q.amp^(4*a-3-η)) (Coupled.product Q.h) :=
  combined.exchange calibrate ha ha' hc hb hη hη'

variable {ι : Type} {l : Filter ι} {Q : ι → Input} {X : Triple}

/-- An ordered limit of fourth gaps for variable field direction and exchange. -/
theorem response_family {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hw : Window radius X)
    (hx : Tendsto (fun i => (Q i).axes) l (𝓝 X))
    (hsmall : Tendsto (fun i => (Q i).amp) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ (Q i).κ = 0 ∧
      0 < (Q i).amp ∧ β*(Q i).amp^3 ≤ |Coupled.product (Q i).field| ∧
      |(Q i).J| ≤ C*(Q i).energy*(Q i).amp) :
    Tendsto (fun w : ι × ℕ => scaledGap (Q w.1) w.2) (l.curry atTop)
      (𝓝 (4 * nodeFactor X * cubic X)) :=
  uniform.family calibrate hC hβ hw hx hsmall hb

theorem isotropic_family {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hx : Tendsto (fun i => (Q i).axes) l (𝓝 1))
    (hsmall : Tendsto (fun i => (Q i).amp) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ (Q i).κ = 0 ∧
      0 < (Q i).amp ∧ β*(Q i).amp^3 ≤ |Coupled.product (Q i).field| ∧
      |(Q i).J| ≤ C*(Q i).energy*(Q i).amp) :
    Tendsto (fun w : ι × ℕ => scaledGap (Q w.1) w.2) (l.curry atTop)
      (𝓝 (6 * Real.sqrt 3 * cubic 1)) ∧
    ∀ᶠ i in l, ∀ᶠ n : ℕ in atTop, 63578/10 < scaledGap (Q i) n ∧ scaledGap (Q i) n < 63628/10 :=
  uniform.isotropic calibrate hC hβ hx hsmall hb

theorem cancellation_family {c r : ℝ} (hc : 0 < c) (hr : 3 ≤ r) (hr' : r < 4)
    (hw : Window radius X) (hx : Tendsto (fun i => (Q i).axes) l (𝓝 X))
    (hq : Tendsto (fun i => (Q i).q) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ 0 < (Q i).q ∧
      c*(Q i).q^r ≤ |signedMass cubic (Q i)|) :
    Tendsto (fun w : ι × ℕ => signedScale cubic (Q w.1) w.2) (l.curry atTop)
      (𝓝 (4 * nodeFactor X)) :=
  combined.family calibrate hc hr hr' hw hx hq hb

/-- No assumption on the central gap or on the net mass is needed. -/
theorem probe_coefficient {c r : ℝ} (hc : 0 < c) (hr : 3 ≤ r) (hr' : r < 4)
    (hw : Window radius X) (hx : Tendsto (fun i => (Q i).axes) l (𝓝 X))
    (hq : Tendsto (fun i => (Q i).q) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ 0 < (Q i).q ∧
      c*(Q i).q^r ≤ |Coupled.product (Q i).field|) :
    Tendsto (fun w : ι × ℕ => extracted (Q w.1) w.2) (l.curry atTop) (𝓝 (cubic X)) :=
  spectroscopy.extract calibrate hc hr hr' hw hx hq hb

/-- For all sufficiently large even sizes, certify the central gap and Chern
orientation from two approximate fourth gaps at the same size. -/
theorem probe_phase {c r τ : ℝ} (hc : 0 < c) (hr : 3 ≤ r)
    (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
      0 < Q.energy → Window radius Q.axes → 0 < Q.q → Q.q < δ →
      ∀ᶠ n in atTop, ∀ x y : ℝ,
        |x-fourthGap (bias Q 27) n| ≤ Q.energy*Q.q^(r+3*τ) →
        |y-fourthGap (bias Q (-27)) n| ≤ Q.energy*Q.q^(r+3*τ) →
        let s := (x-y)/2
        c*Q.energy*Q.q^r ≤ |s| →
          0 < s*signedMass cubic Q ∧ |fourthGap Q n / |s| - 1| ≤ A*Q.q^(3*τ) ∧
          Phase Q (mixedMass cubic Q) (A*Q.q^(3*τ)) s :=
  combined.resolved calibrate hc hr ht he

/-- All sizes and all levels agree. The two effective Chern numbers are opposite. -/
theorem isospectral {X : Triple} (hw : Window radius X) (hX : energyUnit X = 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      let Q := diagonalField X t 0
      spectra (mirror Q) = spectra Q ∧
      Phase Q (magneticMass cubic Q) (A*Q.amp^((1:ℝ)-1/2)) 1 ∧
      Phase (mirror Q) (magneticMass cubic Q) (A*Q.amp^((1:ℝ)-1/2)) (-1) :=
  uniform.twins hw hX

/-- Resolve the sign with the same positive three-spin term in both measurements. -/
theorem single_bias {C β : ℝ} (hc : 0 ≤ C) (hb : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : Input, 0 < Q.energy → Window radius Q.axes →
      Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
      β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp →
      ∀ᶠ n : ℕ in atTop,
        0 < (fourthGap (bias Q 27) n - fourthGap (bias (mirror Q) 27) n)*Coupled.product Q.h :=
  spectroscopy.sign_at_bias calibrate hc hb

/-- Permuting the three couplings preserves both factors in the measured slope. -/
theorem axis_symmetry {X : Triple} (hw : Window radius X) (hx : energyUnit X = 1)
    (π : Equiv.Perm Axis) :
    nodeFactor (X ∘ π) = nodeFactor X ∧ cubic (X ∘ π) = cubic X :=
  ⟨calibrate.node_symm hw π,fixed.symmetry calibrate hw hx π⟩

/-- A common numerical interval for all fields in a fixed angular range.
The size of the exchange window does not depend on the angular range. -/
theorem open_window :
    ∃ w : ℝ, 0 < w ∧ w ≤ radius ∧
    (∀ X, Window w X → 611688/1000 < cubic X ∧ cubic X < 612266/1000 ∧
      63578/10 < slope cubic X ∧ slope cubic X < 63628/10) ∧
    ∀ C β η : ℝ, 0 ≤ C → 0 < β → 0 < η → η < 1 →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
        0 < Q.energy → Window w Q.axes → Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
        β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp →
        Phase Q (magneticMass cubic Q) (A*Q.amp^(1-η)) (Coupled.product Q.h) ∧
        ∀ᶠ n in atTop, 63578/10 < scaledGap Q n ∧ scaledGap Q n < 63628/10 :=
  uniform.tight_band calibrate

/-- One choice independent of direction and volume, covering both enlarged ranges. -/
theorem near_fourth :
    ∃ ε : ℝ → ℝ, Boundary.Control ε ∧ Boundary.Applies radius cubic ε ∧
      Boundary.Branches radius cubic ε ∧ Boundary.MagneticRange radius cubic ε :=
  calibrate.at_boundary spectroscopy

/-- Every compact set avoiding the coordinate planes shares a cutoff and
relative error constant, both at the endpoint and along the spatial paths. -/
theorem compact_directions {S : Set Triple} {C η : ℝ} (hS : IsCompact S)
    (hv : ∀ v ∈ S, Coupled.product v ≠ 0) (hC : 0 ≤ C) (hη : 0 < η) (hη' : η < 1) :
    CompactBound S C η :=
  uniform.compact_bound hS hv hC hη hη'

end Claim

end Kitaev
