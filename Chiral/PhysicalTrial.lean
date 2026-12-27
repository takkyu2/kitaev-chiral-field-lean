module

public import Chiral.PhysicalKet

/-!
# Certified bounds for both full physical residuals
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

namespace Col

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

variable {T R P A : Op d} {D : Ladder d} {E G : Axis → Op d} {a : Axis}

variable [Nonempty d]

theorem sourceX (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) :
    gram R 1 (exactX A T (E a) D wTrial) (exactX A T (E a) D wTrial) ≤
      (3251/10^6)^2 := by
  have hw := basic_checks.1
  have hq := read_bounds hw
  have he : ‖star (edgeAnnihilator A (E a)) - star (port D)‖ ≤ 1/10^9 := by
    rw [← star_sub,norm_star]
    exact hd
  exact gram_transfer hr (by norm_num) (diff_sub he (pay_error h hl hf hd hw))
    (resX_bound hr hf hq.1 hq.2.1 checkW) (by norm_num)

theorem sourceY (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) :
    gram R 1 (exactY A T (E a) D wTrial zTrial) (exactY A T (E a) D wTrial zTrial) ≤
      (27501/10^6)^2 := by
  have hw := basic_checks.1
  have hz := basic_checks.2.1
  have hq := read_bounds hz
  have he : ‖(1 + (4:ℝ) • (A * ket D wTrial)) - (1 + (4:ℝ) • (center D * ket D wTrial))‖ ≤
      32 / 10^9 := by
    rw [add_sub_add_left_eq_sub,← smul_sub,← sub_mul,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact (mul_le_mul_of_nonneg_left (mul_small (center_diff h hd) (ket_norm hf hw))
      (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)
  exact gram_transfer hr (by norm_num) (diff_sub he (pay_error h hl hf hd hz))
    (resY_bound hr hf (read_bounds hw).1 hq.1 hq.2.1 checkZ) (by norm_num)

theorem full_trial (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9)
    (hr : State R) (ht : T*R = 0) (hp : P*R = R) :
    Trial R P T A E a (trial D P wTrial) (trial D P zTrial) (3251/10^6) (27501/10^6) := by
  refine ⟨trial_sector h hf _,trial_sector h hf _,?_,?_⟩
  · rw [gr_both hr (star_one _) (resW_R h ht hp a D wTrial)]
    exact sourceX h hl hf hd hr
  rw [gr_both hr (star_one _) (resZ_R ht hp E a A D wTrial zTrial)]
  exact sourceY h hl hf hd hr

end Col

end Bath

end Defect
end Kitaev
