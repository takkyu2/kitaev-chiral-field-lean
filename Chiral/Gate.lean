module

public import Chiral.DriftSum

/-!
# One local unitary gate with a second-order discretization cost
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ} {C : Obs L → Prop}

theorem perturbed_residual (hp : IsStarProjection P) (H V U A : Op d) :
    ‖(1-P)*(V + bracket H U)*P‖ ≤
      ‖(1-P)*(V + bracket H A)*P‖ + 2*‖H‖*‖A-U‖ := by
  have he : V + bracket H U = V + bracket H A - bracket H (A-U) := by
    unfold bracket; noncomm_ring
  rw [he,mul_sub,sub_mul]
  exact (norm_sub_le _ _).trans (add_le_add_right ((proj_right hp _).trans
    ((proj_left hp.one_sub _).trans (bracket_le _ _))) _)

theorem one_step (hL : 2 ≤ L) (hn : 0 < n) (ha : 0 ≤ a) (hg : 0 < g)
    (hh : V.IsHermitian) (hf : Diagonalizes V D) (hv : Speed V 1 v)
    (hw : Layer V 1 a) (hs : g ≤ E V 4-E V 3)
    {W : Obs L} {F : Frame (Space L)} (hk : W.IsHermitian) (hF : Diagonalizes W F)
    (hK : E W 3 < E W 4) (hc : Change C n (W-V) (a*t))
    (ht : 0 ≤ t) (hq : 24 * (linearBill (big a v n L)*t) ≤ g) :
    Joins C (band D) (band F)
      (24/g*small a v g n L*t + 24/g*quadraticBill (big a v n L)*t^2) := by
  have hd : 4 ≤ Fintype.card (Space L) := le_trans (by decide) (five_le_dim L hL)
  have hb := width_pos (v+1) (by exact_mod_cast hn : 0 < (n:ℝ))
  obtain ⟨U,hu,hG,hU,hl⟩ := hc.localize g hh hf hv hn ha ht
  have hnV := hw.norm
  have hnW := hc.layer.norm
  have hr : ‖(1-band D)*((W-V)+bracket V U)*band D‖ ≤ small a v g n L * t := by
    apply (perturbed_residual (band_proj D) V (W-V) U (drift V D (width (v+1) n) (W-V))).trans
    have hp := drift_residual hd hh hf hg hs hb (W-V)
    have ho := mul_le_mul (damping v g n) hnW (norm_nonneg _) (exp_pos _).le
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hnV (by norm_num : (0:ℝ) ≤ 2)) hl
      (norm_nonneg _) (by positivity)
    exact (add_le_add (hp.trans (mul_le_mul_of_nonneg_left ho
      (by norm_num : (0:ℝ) ≤ 3))) hm).trans_eq (by unfold small; ring)
  have he : V+(W-V) = W := by abel
  have hc' : ‖W-V‖ ≤ big a v n L*t := by
    rw [← mul_assoc] at hnW
    exact hnW.trans (mul_le_mul_of_nonneg_right (big_ge _ _ _ ha) ht)
  have h₁ : (V+(W-V)).IsHermitian := by rw [he]; exact hk
  have h₂ : Diagonalizes (V+(W-V)) F := by rw [he]; exact hF
  have h₃ : E (V+(W-V)) 3 < E (V+(W-V)) 4 := by rw [he]; exact hK
  have hi := step_band hd hh hf h₁ h₂ hg hs h₃ hu (hnV.trans (big_ge _ _ _ ha)) hc' hU hr hq
  refine ⟨NormedSpace.exp U,by simpa only [one_smul] using exp_unit hu 1,
    fun X hx => (hG X hx).exp_left,hi.trans_eq (by ring)⟩

end Thermal
end Kitaev
