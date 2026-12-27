module

public import Chiral.FilterCompare

/-!
# Duhamel estimates under arbitrary bounded linear observations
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
variable {M : Op δ →L[ℂ] Op δ}

def Observed (M : Op δ →L[ℂ] Op δ) (A B X : Op δ) (c : ℝ) (n : ℕ) :=
  ∀ u s : ℝ, s ∈ Set.uIcc 0 u →
    ‖M (evolve B (u-s) (bracket (A-B) (evolve A s X)))‖ ≤ c+c*|u|^n

theorem Observed.flow (h : Observed M A B X c n) (u : ℝ) :
    ‖M (evolve A u X-evolve B u X)‖ ≤ (c+c*|u|^n)*|u| := by
  have hh := (convex_uIcc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => M (evolve B (u-s) (evolve A s X)))
    (f' := fun s => M (Complex.I • evolve B (u-s) (bracket (A-B) (evolve A s X))))
    (C := c+c*|u|^n) (fun s _ => ((M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (blend_deriv A B X u s)).hasDerivWithinAt)
    (fun s hs => by rw [map_smul,norm_smul,Complex.norm_I,one_mul]; exact h u s hs)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [sub_self,sub_zero,evolve,flow_zero,Real.norm_eq_abs,map_sub] using hh

theorem Observed.channel (h : Observed M A B X c n)
    (ha : A.IsHermitian) (hd : Diagonalizes A D) (hb : B.IsHermitian) (hf : Diagonalizes B E')
    (hg : 0 < g) :
    ‖M (Frequency.channel A D g X - Frequency.channel B E' g X)‖ ≤ driftPrice g n 1*c := by
  rw [channel_time ha hd hg,channel_time hb hf hg,← integral_sub
    (window_int hg (evolve_cont _ _) (time0 ha X))
    (window_int hg (evolve_cont _ _) (time0 hb X))]
  have hm := M.integral_comp_comm
      ((window_int hg (evolve_cont _ _) (time0 ha X)).sub
        (window_int hg (evolve_cont _ _) (time0 hb X)))
  simp only [Pi.sub_apply] at hm
  rw [← hm]
  have hh := two_weights (F := fun t => M (evolve A t X-evolve B t X)) (p := n)
    (a := c) (b := c) hg 1 (fun t => by rw [pow_one]; exact h.flow t)
  simp only [windowed,← smul_sub,map_smul] at hh ⊢
  exact hh.trans_eq (by unfold driftPrice; ring)

theorem Observed.anti (h : Observed M A B X c n) (hn : 0 ≤ c) (u : ℝ) :
    ‖M (timeAnti A X u-timeAnti B X u)‖ ≤ (c+c*|u|^n)*|u|^2 := by
  have hi := (evolve_cont A X).intervalIntegrable (μ := volume) 0 u
  have hj := (evolve_cont B X).intervalIntegrable (μ := volume) 0 u
  rw [timeAnti,timeAnti,← smul_sub,← intervalIntegral.integral_sub hi hj,map_smul,norm_smul,
    Complex.norm_I,one_mul,← M.intervalIntegral_comp_comm (hi.sub hj)]
  have he (s) (hs : s ∈ Set.uIoc 0 u) :
      ‖M (evolve A s X-evolve B s X)‖ ≤ (c+c*|u|^n)*|u| := by
    have hh := elapsed (Set.uIoc_subset_uIcc hs)
    apply (h.flow _).trans
    gcongr
  apply (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq
  rw [sub_zero,sq,mul_assoc]

theorem Observed.generator (h : Observed M A B X c n) (hn : 0 ≤ c)
    (ha : A.IsHermitian) (hd : Diagonalizes A D) (hb : B.IsHermitian) (hf : Diagonalizes B E')
    (hg : 0 < g) :
    ‖M (Frequency.generator A D g X - Frequency.generator B E' g X)‖ ≤ driftPrice g n 2*c := by
  rw [generator_time ha hd hg,generator_time hb hf hg,← integral_sub
    (window_int hg (timeAnti_cont _ _) (time1 ha X))
    (window_int hg (timeAnti_cont _ _) (time1 hb X))]
  have hm := M.integral_comp_comm
      ((window_int hg (timeAnti_cont _ _) (time1 ha X)).sub
        (window_int hg (timeAnti_cont _ _) (time1 hb X)))
  simp only [Pi.sub_apply] at hm
  rw [← hm]
  have hh := two_weights (F := fun t => M (timeAnti A X t-timeAnti B X t)) (p := n)
    (a := c) (b := c) hg 2 (h.anti hn)
  simp only [windowed,← smul_sub,map_smul] at hh ⊢
  exact hh.trans_eq (by unfold driftPrice; ring)

end PlaneSpin
end Kitaev
