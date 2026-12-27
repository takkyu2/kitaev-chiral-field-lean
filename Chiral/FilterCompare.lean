module

public import Chiral.FilterDrift

/-!
# Uniform perturbation estimates for the two microscopic filters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Frequency
open scoped MatrixOrder

open Topology
open MeasureTheory NormedSpace
variable {δ : Type} [Fintype δ] [DecidableEq δ] {A B X Y Z : Op δ}
variable {D E' : Frame δ} {t u v w c a b h g : ℝ} {r s n m : ℕ}

def driftPrice (g : ℝ) (n m : ℕ) :=
  (moment m + moment (n+m)*timeScale g^n)*timeScale g^m

theorem driftPrice_nn (hg : 0 < g) (n m : ℕ) : 0 ≤ driftPrice g n m := by
  have := time_pos hg
  have := moment_nn m
  have := moment_nn (n+m)
  unfold driftPrice
  positivity

theorem window_diff (hg : 0 < g) {F G : ℝ → Op δ} (hi : Integrable (windowed g F))
    (hj : Integrable (windowed g G)) (hh : ∀ t, ‖F t-G t‖ ≤ (c+c*|t|^n)*|t|^m) :
    ‖(∫ t, windowed g F t) - (∫ t, windowed g G t)‖ ≤ driftPrice g n m*c := by
  rw [← integral_sub hi hj]
  have he := two_weights (F := fun t => F t-G t) (a := c) (b := c) (p := n) hg m hh
  simp only [windowed,smul_sub] at he
  exact he.trans_eq (by unfold driftPrice; ring)

theorem LinearCost.channel (hc : LinearCost A B X c n) (hn : 0 ≤ c)
    (ha : A.IsHermitian) (hd : Diagonalizes A D) (hb : B.IsHermitian) (hf : Diagonalizes B E')
    (hg : 0 < g) :
    ‖Frequency.channel A D g X - Frequency.channel B E' g X‖ ≤ driftPrice g n 1*c := by
  rw [channel_time ha hd hg,channel_time hb hf hg]
  apply window_diff hg (window_int hg (evolve_cont _ _) (time0 ha X))
    (window_int hg (evolve_cont _ _) (time0 hb X))
  intro t
  exact (hc.flow hb hn (le_refl |t|)).trans_eq (by rw [add_mul,pow_one,pow_succ,mul_assoc])

theorem LinearCost.generator (hc : LinearCost A B X c n) (hn : 0 ≤ c)
    (ha : A.IsHermitian) (hd : Diagonalizes A D) (hb : B.IsHermitian) (hf : Diagonalizes B E')
    (hg : 0 < g) :
    ‖Frequency.generator A D g X - Frequency.generator B E' g X‖ ≤ driftPrice g n 2*c := by
  rw [generator_time ha hd hg,generator_time hb hf hg]
  apply window_diff hg (window_int hg (timeAnti_cont _ _) (time1 ha X))
    (window_int hg (timeAnti_cont _ _) (time1 hb X))
  intro t
  rw [timeAnti,timeAnti,← smul_sub,norm_smul,Complex.norm_I,one_mul,← intervalIntegral.integral_sub
    ((evolve_cont _ _).intervalIntegrable _ _) ((evolve_cont _ _).intervalIntegrable _ _)]
  have he (s) (hs : s ∈ Set.uIoc 0 t) :
      ‖evolve A s X-evolve B s X‖ ≤ c*|t|^1+c*|t|^(n+1) :=
    hc.flow hb hn (elapsed (Set.uIoc_subset_uIcc hs))
  apply (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq
  rw [sub_zero,pow_succ]
  ring

end PlaneSpin
end Kitaev
