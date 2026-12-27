module

public import Chiral.MoveChannel
public import Chiral.MatchFacts

/-!
# Replacing a compressed representative at a smaller filter scale
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {H D X Y Z P Q V W : Obs L}
variable {F G : Frame (Space L)} {z w : ℂ} {t a b s e g : ℝ}

open Scale

theorem filter_match {c : Chart H} (h : Matches (under c t) X Y z)
    (hh : H.IsHermitian) (hf : Diagonalizes H F) (hg : 0 < g)
    (hs : s ≤ t) (hb : s ≤ E H 1+g/2) :
    Matches (under c s) X (channel H F g Y) z := by
  have he := restrict_match h hh hf hs
  rw [match_eq] at *
  rw [← channel_translate hh hf hg]
  exact Eq.trans he (Eq.symm (channel_preserves c hh hf hg hb _))

theorem replace_input {c : Chart H} (h : Protected H D b a) (ha : a ≤ 1/2)
    (he : 0 < e) (hb : 6*e < b) (hf : Diagonalizes H F) (hg : Diagonalizes (H+D) G)
    (hm : Matches (under c (E H 1+3*e)) X Y z) :
    Kills H (E H 1+2*e) (channel (H+D) G e X - channel H F e Y - z • (1:Obs L)) ∧
    ‖z‖ ≤ ‖X‖+‖Y‖ := by
  have hv := h.channel ha he hb hf hg ((match_eq c).mp hm)
  rw [channel_translate h.herm hf he,← sub_sub] at hv
  exact ⟨hv,compare_scalar hm (under_proj _ _) (ground_unit h.herm c (by linarith))⟩

/-- The previous spin representative can be discarded. Reuse the original
source to compute the next one. Nothing is assumed about the high spectrum. -/
theorem one_side {c : Chart H} (h : Protected H D b a) (ha : a ≤ 1/2)
    (he : 0 < e) (hb : 6*e < b) (hf : Diagonalizes H F) (hg : Diagonalizes (H+D) G)
    (ht : E H 1+3*e ≤ t) (ho : Matches (under c t) V X z)
    (hn : Matches (under c (E H 1+3*e)) V Y w) :
    Kills H (E H 1+2*e) (channel (H+D) G e X - channel H F e Y - (w-z) • (1:Obs L)) ∧
    ‖w-z‖ ≤ ‖X‖+‖Y‖ ∧ Matches (under c (E H 1+e/2)) V (channel H F e Y) w := by
  have hv := replace_input h ha he hb hf hg (change_match (restrict_match ho h.herm hf ht) hn)
  exact ⟨hv.1,hv.2,filter_match hn h.herm hf he (by linarith) le_rfl⟩

theorem one_side_pair {c : Chart H} (h : Protected H D b a) (ha : a ≤ 1/2)
    (he : 0 < e) (hb : 6*e < b) (hf : Diagonalizes H F) (hg : Diagonalizes (H+D) G)
    (ht : E H 1+3*e ≤ t) (ho : Matches (under c t) V X z)
    (hn : Matches (under c (E H 1+3*e)) V Y w) {q : ℂ}
    (hr : Matches (under c (E H 1+3*e)) P Q q) :
    Kills H (E H 1+2*e)
      (channel (H+D) G e (X+P) - (channel H F e Y+channel H F e Q) - (w+q-z) • (1:Obs L)) ∧
    ‖w+q-z‖ ≤ ‖X+P‖+‖Y+Q‖ ∧ Matches (under c (E H 1+e/2)) V (channel H F e Y) w := by
  have hv := merge_match ho (show Matches (under c t) P P 0 by simp [Matches])
  rw [add_zero] at hv
  have hm := one_side h ha he hb hf hg ht hv (merge_match hn hr)
  have hadd : channel H F e (Y+Q) = channel H F e Y + channel H F e Q := by
    simp only [Frequency.channel,act,mul_add,add_mul,smul_add,Finset.sum_add_distrib]
  rw [hadd] at hm
  exact ⟨hm.1,hm.2.1,filter_match hn h.herm hf he (by linarith) le_rfl⟩

end Iteration
end Kitaev
