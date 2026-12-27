module

public import Chiral.RoundData

/-!
# One-centre matching with a common power budget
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

theorem match_budget (hc : 1 ≤ c) (hw : 0 ≤ w) (hs : x+z ≤ w) :
    c*(2*w) + (c*x + c*z) + (2*w+(x+z)) ≤ 6*c*w := by
  linarith only [hs,mul_le_mul_of_nonneg_left hs (zero_le_one.trans hc),
    le_mul_of_one_le_left hw hc]

theorem Running.center (h : Running A d V l e u v w y a D X P) (ha : a ≤ 1/2)
    (hg : 0 < g) (he : 8*g ≤ e) (hc : 1 ≤ c) (hl : n ≤ l)
    (hv : 0 ≤ v) (hv' : v ≤ B) (hf : Diagonalizes H F) (ht : Diagonalizes (H+D) G)
    (hr : Ready H n g B c) (hk : Ready (H+D) n g B c)
    (hs : x+z ≤ w) (p : Cell L)
    (hV : Lifts (under d (E H 1+3*g)) p (V p) n x B)
    (hP : Lifts (under d (E H 1+3*g)) p (P p) n z B) :
    ∃ (Y Q W : Obs L) (k : ℂ), star k = k ∧ Y.IsHermitian ∧ Q.IsHermitian ∧ W.IsHermitian ∧
      Envelope p n Y (c*x) B ∧ Envelope p n Q (c*z) B ∧ Envelope p n W (6*c*w) B ∧
      Carries d (E H 1+g/2) (V p) Y ∧ Kills H (E H 1+2*g) W ∧
      channel (H+D) G g (X p+P p) = W+(Y+Q)+k • (1:Obs L) := by
  obtain ⟨Y,i,hY,hi,hy,ey⟩ := hV
  obtain ⟨Q,j,hQ,hj,hq,eq⟩ := hP
  have hw := ((h.total p).sharpen hv hl).mono hv le_rfl hv'
  have heY := hr.low hf ey
  have heQ := hr.low hf eq
  obtain ⟨h₁,W,k,hk',hw',h₂,h₃,h₄⟩ :=
    layer_match h.keep ha hg (by linarith) hf ht (by linarith) (h.lead p)
      hy hi hq hj (by positivity) (h.herm p) hY hQ (add_le_add hw.norm (ey.add eq).norm)
      (hk.low ht hw) heY heQ
  exact ⟨_,_,_,k,hk',channel_herm H F g hY,channel_herm H F g hQ,hw',heY,heQ,
    h₂.mono (by positivity) (match_budget hc h.nn hs) le_rfl,h₁,h₃,h₄⟩

theorem match_total (hx : Envelope p (n+10) Z (c*x) B)
    {J K : Obs L} (hp : Envelope p (n+10) J (c*z) B)
    (hh : (B:ℝ) ≤ v) (hr : Envelope p n K r v) :
    Envelope p n (Z+(J+K)) (2*(c*x)+(2*(c*z)+r)) v ∧
      Envelope p n (J+K) (2*(c*z)+r) v := by
  have h₁ := (hx.sharpen (by positivity) (show n ≤ n+10 by omega)).mono (by positivity) le_rfl hh
  have h₂ := (hp.sharpen (by positivity) (show n ≤ n+10 by omega)).mono (by positivity) le_rfl hh
  exact ⟨h₁.add (h₂.add hr),h₂.add hr⟩

end Iteration
end Kitaev
