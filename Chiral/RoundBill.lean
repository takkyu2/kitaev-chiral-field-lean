module

public import Chiral.RoundData

/-!
# Numerical conditions for a single inductive step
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

def newError (c g w : ℝ) (B : ℕ) := 12*c^4*B^2*(2*w)^2/g

structure Bill (l n m B M : ℕ) (e u v w a g f t s b r c x z : ℝ) : Prop where
  order : 6 ≤ n
  high : n+2*m+26 ≤ l
  pace : SpaceStep l m u e g r c B
  span : TailStep n m B c t
  old : 0 ≤ v
  fits : v ≤ B
  separate : 8*g ≤ e
  small : a ≤ 1/2
  time : 8*(c*B) ≤ f
  speed : B^2*(c*(6*c*w)) ≤ g
  loss : (B:ℝ) ≤ (M:ℝ)^8/g
  increase : a+lossFactor (2*(6*c*w)) g M ≤ b
  pieces : x+z ≤ w
  total : 2*(c*x)+(2*(c*z)+newError c g w B) ≤ s

theorem Bill.full (h : Bill l n m B M e u v w a g f t s b r c x z) (hw : 0 ≤ w) :
    B^2*(c*(2*w)) ≤ g := by
  have hh := h.pace.one
  apply le_trans _ h.speed
  gcongr
  linarith only [hh]

theorem Bill.ref (h : Bill l n m B M e u v w a g f t s b r c x z) (ht : Timed H l u e) :
    Timed H n f g := by
  have hl := h.high
  have hn := h.order
  have hh := h.pace
  have hu := hh.ratio
  have hc := hh.one
  have hw : (B:ℝ) ≤ f := by
    have := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) B) hc
    linarith only [this,h.time,show (0:ℝ) ≤ B by positivity]
  have hx : Timed H l f g := ht.next (by omega) hh.nonneg hh.prev hu hh.time hc
    (hh.power.trans (pow_le_pow_right₀ hc (by omega))) (hh.radius.trans hw)
  exact fun t hu => (hx t hu).down (by omega) ((Nat.cast_nonneg _).trans hw)

theorem round_eq {k : Cell L → ℂ} (hu : star U = -U)
    (hk : ∀ p, star (k p) = k p) (he : flow U 1 A = H+D+∑ p, (V p + R p))
    (hv : ∀ p, V p = W p + (Y p + Q p) + k p • (1:Obs L)) :
    Related A (H+(D+∑ p, W p)+∑ p, (Y p+(Q p+R p))) := by
  apply Related.flow hu (show star (∑ p, k p) = _ by
    rw [star_sum]; exact Finset.sum_congr rfl fun i _ => hk i)
  rw [he]
  simp only [hv,Finset.sum_add_distrib,Finset.sum_smul]
  abel

end Iteration
end Kitaev
