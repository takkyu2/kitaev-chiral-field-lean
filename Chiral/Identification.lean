module

public import Chiral.MainStatement

/-!
# Reading the microscopic coefficient from the fourth spin level
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {ρ ρ' t κ M e : ℝ} {g g' : Triple → ℝ} {X : Triple} {Q : Input}

theorem FiniteBand.estimate (h : FiniteBand Q M e) :
    ∀ᶠ n in atTop, |fourthGap Q n / M - 1| ≤ e := by
  obtain ⟨_,a,F,_,_,hs⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop N] with n hn
  have : NeZero (n+1+(n+1)) := ⟨by omega⟩
  exact (hN (n+1+(n+1)) (by omega) ⟨n+1,rfl⟩).2.2

/-- Upper limit of the normalized fourth gap along even torus sizes, with no assertion of convergence at fixed field. -/
theorem FiniteBand.limsup (h : FiniteBand Q M e) :
    Filter.limsup (fun n => |fourthGap Q n / M - 1|) atTop ≤ e :=
  limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ => abs_nonneg _) h.estimate

/-- First take all sufficiently large even sides, then all sufficiently small t > 0. -/
def ordered : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)).curry atTop

theorem ordered_neBot : ordered.NeBot := by
  refine ⟨fun h => ?_⟩
  have h₀ : ∀ᶠ _ in ordered, False := by rw [h]; simp
  obtain ⟨_,ht⟩ := (eventually_curry_iff.mp h₀).exists
  exact ht.exists.choose_spec

/-- Equal field components and nonzero simultaneous exchange J=t. -/
def diagonalField (X : Triple) (t κ : ℝ) : Input := ⟨X,t,t • (1:Triple),κ⟩

theorem diagonal_axes (hX : energyUnit X = 1) :
    (diagonalField X t κ).axes = X := by
  funext a
  simp [Input.axes,Coupled.normalize,Input.energy,diagonalField,hX]

theorem diagonal_product (X : Triple) (t κ : ℝ) :
    Coupled.product (diagonalField X t κ).h = t^3 := by
  simp [diagonalField,Coupled.product]
  ring

theorem diagonal_size (X : Triple) (ht : 0 < t) (κ : ℝ) :
    magSize (diagonalField X t κ).h = 3*t := by
  simp [magSize,diagonalField,abs_of_pos ht]
  ring

theorem diagonal_amp (hX : energyUnit X = 1) (ht : 0 < t) (κ : ℝ) :
    (diagonalField X t κ).amp = 3*t := by
  rw [Input.amp,diagonal_size X ht,show (diagonalField X t κ).energy = 1 from hX,div_one]

theorem diagonal_mass (hX : energyUnit X = 1) (ht : 0 < t) (g : Triple → ℝ) :
    magneticMass g (diagonalField X t 0) = 4 * nodeFactor X * t^3 * g X := by
  rw [magneticMass,diagonal_axes hX,diagonal_product,abs_of_pos (pow_pos ht 3),
    show (diagonalField X t 0).energy = 1 from hX]
  ring

/-- This observable uses no perturbative coefficient, dressing, or reference system. -/
def observed (X : Triple) (p : ℝ × ℕ) :=
  fourthGap (diagonalField X p.1 0) p.2 / (4 * nodeFactor X * p.1^3)

theorem right_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem Directions.identify (h : Directions ρ g) (hw : Window ρ X)
    (hX : energyUnit X = 1) : Tendsto (observed X) ordered (𝓝 (g X)) := by
  obtain ⟨A,δ,_,hδ,hs⟩ := h 1 (1/2) 1 zero_le_one
    (by simp [Coupled.product]) (by norm_num) (by norm_num)
  have h₀ : Tendsto (fun t : ℝ => 3*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_zero.const_mul 3
  have h₁ : Tendsto (fun t : ℝ => A*(3*t)^((1:ℝ)-1/2) * |g X|) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < (1:ℝ)-1/2 := by norm_num
    simpa only [Real.zero_rpow hp.ne',mul_zero,zero_mul] using
      ((h₀.rpow_const (Or.inr hp.le)).const_mul A).mul_const |g X|
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_mem_nhdsWithin,h₀.eventually_lt_const hδ,
    h₁.eventually_lt_const hε] with t ht hb he
  change 0 < t at ht
  have hk : (diagonalField X t 0).energy = 1 := hX
  have hf := (hs (diagonalField X t 0) (by rw [hk]; norm_num)
    (by rwa [diagonal_axes hX]) rfl t ht.ne' rfl
    (by rw [hk,diagonal_amp hX ht]; change |t| ≤ 1*1*(3*t); rw [abs_of_pos ht]; linarith)
    (by rwa [diagonal_amp hX ht])).1
  rw [diagonal_mass hX ht,diagonal_amp hX ht] at hf
  have hg : g X ≠ 0 := fun heq => by
    have hh := hf.1
    rw [heq,mul_zero] at hh
    exact lt_irrefl _ hh
  filter_upwards [hf.estimate] with n hn
  have h₂ := (mul_le_mul_of_nonneg_right hn (abs_nonneg (g X))).trans_lt he
  rw [← abs_mul,sub_mul,one_mul,← div_div,div_mul_cancel₀ _ hg] at h₂
  rw [Real.dist_eq]
  exact h₂

/-- Agreement holds on the normalized physical section of the two windows. -/
theorem Directions.unique (h : Directions ρ g) (h' : Directions ρ' g')
    (hw : Window ρ X) (hw' : Window ρ' X) (hX : energyUnit X = 1) : g X = g' X := by
  have := ordered_neBot
  exact tendsto_nhds_unique (h.identify hw hX) (h'.identify hw' hX)

end Claim
end Kitaev
