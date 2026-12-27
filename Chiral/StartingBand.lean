module

public import Chiral.FormLevels
public import Chiral.BandFilter

/-!
# Initial separation without assuming a gap for the final path
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {i j k n : ℕ}
variable {H K D A X Y P Q R U V : Op d} {F G : Frame d}
variable {a b c e f g m r s t u v w ε : ℝ}

theorem Clear.start (h : Clear H g) (hd : Protected H D e a)
    (ha : 0 ≤ a) (hu : a ≤ 1/8) (he : 4*g ≤ e) :
    low3 (H+D) = low3 H := by
  obtain ⟨F,hf,h₁⟩ := low3_spec h.herm
  obtain ⟨G,hk,h₂⟩ := low3_spec hd.model
  have hv : E (H+D) 3 < E H 1+2*g := by
    have hz : (H+D) ≤ (1+a) • H+(-(a*E H 1)) • (1:Op d) := by
      apply (add_le_add_right hd.bound.1 H).trans_eq
      unfold aboveFirst; module
    have hdim := h.dim
    have ht := upper_affine h.herm hd.model (by positivity) (k := 2) (by omega) hz
    norm_num only [Nat.reduceAdd] at ht
    linarith only [ht,h.width,mul_le_mul_of_nonneg_left h.width ha,
      mul_le_mul_of_nonneg_right hu h.pos.le,h.pos]
  have hw : E H 1+4*g ≤ E (H+D) 4 := by
    have hz : (1-a) • H+(a*E H 1) • (1:Op d) ≤ H+D := by
      rw [← sub_nonneg]
      have hx := sub_nonneg.mpr hd.bound.2
      convert hx using 1
      unfold aboveFirst; module
    have ht := lower_affine h.herm hd.model (by linarith) (k := 3) h.dim hz
    norm_num only [Nat.reduceAdd] at ht
    have hg := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr
      (E_mono h.herm (by decide : 1 ≤ 1) (by decide) h.dim))
    linarith only [ht,hg,h.gap,h.pos]
  rw [h₁,h₂]
  exact (same_band hd (by linarith) hf hk (by linarith [h.pos,h.width])
    (by linarith) (by linarith [h.width,h.pos]) (by linarith [h.gap,h.pos])).symm

end FinalStep
end Kitaev
