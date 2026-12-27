module

public import Chiral.AddProtected
public import Chiral.OneSide

/-!
# The filtered counterterm at one centre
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

open Scale Propagation
variable {p : Cell L} {n : ℕ} {x y u v f : ℝ}

theorem scalar_envelope (p : Cell L) (n : ℕ) (hv : 0 ≤ v) (hz : ‖z‖ ≤ a) :
    Envelope p n (z • (1:Obs L)) a v := by
  have := (norm_nonneg z).trans hz
  refine ⟨by rw [norm_smul,norm_one,mul_one]; exact hz,fun r => ?_⟩
  have hl : Local (p,false) r (z • (1:Obs L)) := fun _ _ _ => (Commute.one_left _).smul_left _
  have he := loss_app hl (z • (1:Obs L))
  rw [sub_self,norm_zero,mul_zero,norm_le_zero_iff] at he
  rw [he,norm_zero,zero_mul]
  positivity

structure Carries (c : Chart H) (t : ℝ) (V X : Obs L) : Prop where
  ok : ∃ z, star z = z ∧ Matches (under c t) V X z

theorem carries_self (c : Chart H) (t : ℝ) (X : Obs L) : Carries c t X X :=
  ⟨0,star_zero _,by simp [Matches]⟩

theorem layer_match {c : Chart H} (h : Protected H D b a) (ha : a ≤ 1/2)
    (he : 0 < e) (hb : 6*e < b) (hf : Diagonalizes H F) (hg : Diagonalizes (H+D) G)
    (ht : E H 1+3*e ≤ t) (ho : Carries c t V X)
    (hn : Matches (under c (E H 1+3*e)) V Y w) (hw : star w = w)
    (hr : Matches (under c (E H 1+3*e)) P Q z) (hz : star z = z)
    (hv : 0 ≤ v) (hX : (X+P).IsHermitian) (hY : Y.IsHermitian) (hQ : Q.IsHermitian)
    (hu : ‖X+P‖+‖Y+Q‖ ≤ u)
    (hA : Envelope p n (channel (H+D) G e (X+P)) x v)
    (hB : Envelope p n (channel H F e Y) y v)
    (hC : Envelope p n (channel H F e Q) f v) :
    Carries c (E H 1+e/2) V (channel H F e Y) ∧
    ∃ (R : Obs L) (k : ℂ), star k = k ∧ R.IsHermitian ∧ Envelope p n R (x+(y+f)+u) v ∧
      Kills H (E H 1+2*e) R ∧
      channel (H+D) G e (X+P) = R + (channel H F e Y+channel H F e Q) + k • (1:Obs L) := by
  obtain ⟨j,hj,hJ⟩ := ho.ok
  obtain ⟨hk,hs,hm⟩ := one_side_pair h ha he hb hf hg ht hJ hn hr
  have hZ : star (w+z-j) = w+z-j := by rw [star_sub,star_add,hw,hz,hj]
  have hh : ((w+z-j) • (1:Obs L)).IsHermitian := by
    change star _ = _
    rw [star_smul,hZ,star_one]
  exact ⟨⟨w,hw,hm⟩,_,w+z-j,hZ,
    ((channel_herm _ _ _ hX).sub ((channel_herm _ _ _ hY).add (channel_herm _ _ _ hQ))).sub hh,
    (hA.sub (hB.add hC)).sub (scalar_envelope _ _ hv (hs.trans hu)),hk,by abel⟩

end Iteration
end Kitaev
