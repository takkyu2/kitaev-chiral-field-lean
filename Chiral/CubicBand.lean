module

public import Chiral.MetricTrial

/-!
# Two-sided certification of the angular response using three Gram bounds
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

theorem Z_lower (hr : State R) (hf : Frame T R P D) (hp : P*R = R) :
    1199/100 ≤ Wick.scalar R (trial D P zTrial) := by
  rw [show Wick.scalar R (trial D P zTrial) = gram R 1 1 (trial D P zTrial)
    by simp [Wick.gram,Wick.scalar],gr_right (trial_R hp D zTrial),
    gr_vac_ket hr hf (read_bounds basic_checks.2.1).1,le_div_iff₀ scale_pos]
  have hz : 1199 * scale ≤ 100 * emptyKey zTrial := by decide +kernel
  have hu : 1199 * (scale:ℝ) ≤ 100 * (emptyKey zTrial:ℝ) := by exact_mod_cast hz
  linarith only [hu]

theorem angular_band {B : Op d} (hr : State R) (hb : 0 ≤ B) (Z : Axis → Op d)
    (hd : Wick.scalar R B ≤ 25748/10000)
    (hu : ∀ a, 1199/100 ≤ Wick.scalar R (Z a))
    (hz : ∀ a, |Wick.scalar R (Z a)| ≤ 12)
    (ho : ∀ a, 29564/1000 ≤ gram R B 1 (Z a))
    (he : ∀ a, gram R B (Z a) (Z a) ≤ 446001/1000) :
    2741/10 ≤ angular R B Z ∧ angular R B Z ≤ 4341/10 := by
  have hs : 1199/100 ≤ avgZ R Z ∧ avgZ R Z ≤ 12 := by
    unfold avgZ
    constructor
    · linarith only [hu 0,hu 1,hu 2]
    linarith only [(abs_le.mp (hz 0)).2,(abs_le.mp (hz 1)).2,(abs_le.mp (hz 2)).2]
  have hp : 29564/1000 ≤ avgO R B Z := by unfold avgO; linarith only [ho 0,ho 1,ho 2]
  have hv : avgB R B Z ≤ 446001/1000 := by unfold avgB; linarith only [he 0,he 1,he 2]
  have hn : 0 ≤ Wick.scalar R B := by
    simpa [Wick.gram,Wick.scalar] using gram_nn hr hb 1
  constructor
  · by_contra! hc
    have hd' : 3 * avgB R B Z + 6 * (angular R B Z + avgZ R Z) ≤
        3*(446001/1000) + 6*(2741/10+12) := by linarith only [hv,hc,hs.2]
    have hj := (gram_three hr hb Z).trans ((mul_le_mul_of_nonneg_left hd' hn).trans
      (mul_le_mul_of_nonneg_right hd (by norm_num)))
    linarith only [hj,pow_le_pow_left₀ (by norm_num) hp 2]
  have hq (i : Axis) : gram R B (Z i) (Z i) ≤ (2112/100)^2 := (he i).trans (by norm_num)
  have hh (i j) := (abs_le.mp (gram_abs hr hb (hq i) (hq j) (by norm_num) (by norm_num))).2
  unfold angular
  unfold avgZ at hs
  linarith only [hs.1,hh 0 2,hh 1 0,hh 2 1]

theorem star_band [Nonempty d] (h : StarSystem P T A E G) (hl : EdgeClifford E)
    (hr : State R) (ht : T*R = 0) (hp : P*R = R)
    (hb : ∀ a, ‖termR A G a‖ ≤ 100000/21904)
    (hc : ∀ a, ∃ D, Frame T R P D ∧ ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) :
    488 < 2 * coefficient R A T E G ∧ 2 * coefficient R A T E G < 928 := by
  choose D hf hd using hc
  let W (a : Axis) := trial (D a) P wTrial
  let Z (a : Axis) := trial (D a) P zTrial
  have he (a : Axis) := B_bound h hl (hf a) (hd a) hr ht hp
  have hh := angular_band hr (zero_le_one.trans h.metric_lower) Z
    (D_bound h hl (hf 0) (hd 0) hr ht) (fun a => Z_lower hr (hf a) hp)
    (fun a => Z_bound hr (hf a) hp) (fun a => O_bound h hl (hf a) (hd a) hr ht hp) he
  have hx := h.certify (s := 869/10000) (r := 397/1000) (u := 685/1000) (v := 2112/100)
    (ε := 0) hr hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb W Z (fun a => full_trial h hl (hf a) (hd a) hr ht hp)
    (by norm_num) (by norm_num) (by norm_num) (fun a => (he a).trans (by norm_num))
    (show |angular R (metric T E) Z - angular R (metric T E) Z| ≤ 0 by simp)
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp hx).1,(abs_le.mp hx).2]

end Col

end Bath

end Defect
end Kitaev
