module

public import Chiral.PlaneValue

/-!
# Uniform convergence of the two spin readouts at the isotropic Dirac points
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

def isotropic : ℝ := Classical.choose plane_interval

theorem isotropic_result :
    488 ≤ isotropic ∧ isotropic ≤ 928 ∧ Tendsto value world (𝓝 isotropic) :=
  Classical.choose_spec plane_interval

theorem uniform_interval {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → Even L →
      ∀ g : Gauge L, nflux g = 0 → periodic g →
      ∀ Q : Obs L, VacuumBlock g 1 1 Q →
      ∀ (i : Site L) (f : Site L → ℝ), Silent i f →
        |2 * spinValue g Q f i - isotropic| < ε := by
  have hv := Metric.tendsto_nhds.mp isotropic_result.2.2 ε he
  rw [world,eventually_comap,eventually_atTop] at hv
  obtain ⟨N,hN⟩ := hv
  refine ⟨max N (10^430),?_⟩
  intro L inst hL hl g hg hp Q hQ i f hf
  let p : Point := ⟨L,(max_le_iff.mp hL).2,hl,g,hg,hp,Q,hQ,i,f,hf⟩
  have h := hN L (max_le_iff.mp hL).1 p rfl
  rw [Real.dist_eq] at h
  exact h

theorem isotropic_unique {z : ℝ} (h : Tendsto value world (𝓝 z)) : z = isotropic :=
  tendsto_nhds_unique h isotropic_result.2.2

theorem uniform_response {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → 6 ∣ L →
      ∃ (g : Gauge L) (Q : Obs L), nflux g = 0 ∧ periodic g ∧ VacuumBlock g 1 1 Q ∧
        ∀ i : Site L, ∃ f k l, Silent i f ∧ Drive i f k x ∧ Drive i f l y ∧
          let X := induce (rails g) f k
          let Y := induce (rails g) f l
          readout Q X Y (spinThree i) = 3 * Complex.I ∧
          ‖readout Q X Y (spinPaths g i) / readout Q X Y (spinThree i) -
            (isotropic:ℂ)‖ < ε := by
  obtain ⟨N,hN⟩ := uniform_interval he
  refine ⟨max N (10^430),?_⟩
  intro L inst hL h6
  have hs := max_le_iff.mp hL
  have hl := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans h6)
  obtain ⟨g,Q,hg,hp,hQ,hv⟩ := finite_cubic hs.2 h6
  refine ⟨g,Q,hg,hp,hQ,fun i => ?_⟩
  obtain ⟨f,k,l,hf,hk,hl',_,_,ht,hr,_⟩ := hv i
  refine ⟨f,k,l,hf,hk,hl',ht,?_⟩
  rw [hr,mul_div_cancel_right₀ _ (by rw [ht]; exact mul_ne_zero (by norm_num) Complex.I_ne_zero),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hN L hs.1 hl g hg hp Q hQ i f hf

end Plane

end Defect
end Kitaev
