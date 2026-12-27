module

public import Chiral.RoundBill
public import Chiral.RoundCenter

/-!
# Closure of a full filtered step, including both propagation estimates
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

open Scale
variable {L : ℕ} [NeZero L] {p : Cell L} {m n j l N B M : ℕ}
variable {H A D U Z : Obs L} {d : Chart H} {X Y P Q V W R T : Cell L → Obs L}
variable {F G : Frame (Space L)} {a b c e f g t u v w x y z r s : ℝ}

set_option maxHeartbeats 600000 in
theorem Running.step {y' : ℝ} (h : Running A d V l e u v w y a D X P)
    (hc : Bill l n m B M e u v w a g f t s b r c x z)
    (hy' : 2*(c*z)+newError c g w B ≤ y') (hl : AdmitsLoss H M g)
    (hV : ∀ p, Lifts (under d (E H 1+3*g)) p (V p) (n+10) x B)
    (hP : ∀ p, Lifts (under d (E H 1+3*g)) p (P p) (n+10) z B) :
    Reached A d V n g f t s y' b := by
  obtain ⟨F,hf⟩ := eigenbasis_exists h.keep.herm
  obtain ⟨G,hg⟩ := eigenbasis_exists h.keep.model
  have hh := hc.high
  have hn := hc.order
  have hp := hc.pace
  have he := hp.pos
  have hs := hc.separate
  have hi := hp.one
  have ht := (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) B) hi).trans hc.span.longer
  have ht' := (Nat.cast_nonneg _).trans ht
  let I := n+m+8+4+6
  have hi' : I+m+8 ≤ l := by unfold I; omega
  have hu (p) := ((h.total p).sharpen hc.old (show I ≤ l by omega)).mono hc.old le_rfl hc.fits
  obtain ⟨U,R,hU,hR,hr,hd⟩ :=
    hc.span.apply h.keep.model hg he (hp.ready h.keep.model h.cone hi') (hc.full h.nn) h.herm hu
  have hmatch (p) := h.center hc.small he hs hi (show n+10 ≤ l by omega) hc.old hc.fits hf hg
    (hp.ready h.keep.herm h.start (by omega)) (hp.ready h.keep.model h.cone (by omega))
    hc.pieces p (hV p) (hP p)
  choose Y Q W k hk hY hQ hW ey eq ew hcarry hkill hsplit using hmatch
  have h₁ := (h.keep.add hl (by linarith) (by omega) (by positivity) hc.loss hW ew hkill).weaken
    hc.increase
  have h₂ (p) := match_total (ey p) (eq p) ht (hr p)
  have h₃ : Timed (H+D+∑ p, W p) n f g :=
    hp.move h.keep.model h.cone (by omega) (by omega) hc.span.pos (sum_herm hW)
      ⟨W,rfl,ew⟩ hc.speed hc.time
  rw [add_assoc] at h₃
  refine ⟨D+∑ p, W p,Y,fun p => Q p+R p,?_,h₁,hcarry,?_,?_,?_,?_,hc.ref h.start,h₃⟩
  · exact h.rel.trans (round_eq hU hk hd hsplit)
  · exact fun q => (hY q).add ((hQ q).add (hR q))
  · exact fun q => (hQ q).add (hR q)
  · exact fun q => (h₂ q).1.mono ht' hc.total le_rfl
  · exact fun q => (h₂ q).2.mono ht' hy' le_rfl

end Iteration
end Kitaev
