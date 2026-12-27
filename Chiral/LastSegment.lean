module

public import Chiral.MovedFilter
public import Chiral.FineTransport
public import Chiral.Tracked

/-!
# Closing one increment of the final interpolation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

open Scale
variable {L : ℕ} [NeZero L] {p q : Cell L} {B N n j k l s : ℕ}
variable {H K D A X Y P Q R U V : Obs L} {F G : Frame (Space L)}
variable {a b c e f g m r t u v w ε δ : ℝ}

variable {T : Cell L → Obs L}
open NormedSpace

def ramp (K : Obs L) (T : Cell L → Obs L) (t : ℝ) := K+t • ∑ p, T p

structure Segment (H K : Obs L) (T : Cell L → Obs L) (F : Frame (Space L))
    (B k : ℕ) (a b c g ε v m w : ℝ) : Prop where
  budget : LocalControl H F g (m*(m*w)) b c ε v
  layer : ∀ p, (T p).IsHermitian
  size : ∀ p, Envelope p 12 (T p) w B
  body : ∀ p, Envelope p (order k+6) (T p) w B
  model : K.IsHermitian
  pace : TailStep 12 k B m v
  weak : B^2*(m*w/g) ≤ 1
  low : ∀ t, 0 ≤ t → t ≤ 1 → Ready (ramp K T t) 12 g B m
  high : ∀ t, 0 ≤ t → t ≤ 1 → Ready (ramp K T t) (order k+6) g B m
  start : 0 ≤ a
  total : 0 ≤ b
  error : 0 < c
  relative : a+b ≤ 1/8
  scalar : 2*c ≤ g

def Carried (H K : Obs L) (T : Cell L → Obs L) (B k : ℕ)
    (a b c g ε m w t : ℝ) : Prop :=
  ∃ U, Tracked H (ramp K T t) U a b c ε t ∧ Moves U B (order k) (m*w/g) t

namespace Segment
variable (h : Segment H K T F B k a b c g ε v m w)
include h

theorem herm (t : ℝ) : (ramp K T t).IsHermitian :=
  h.model.add ((sum_herm h.layer).smul (star_trivial t))

set_option maxHeartbeats 600000 in
theorem advance (ht : 0 ≤ t) (hu : t+u ≤ 1)
    (hm : Fine (radiusBill K (∑ p, T p) g) g ε c u)
    (hc : Carried H K T B k a b c g ε m w t) :
    Carried H K T B k a b c g ε m w (t+u) := by
  obtain ⟨U,hU,hmv⟩ := hc
  let A := ramp K T t
  have ht' : t ≤ 1 := by linarith [hm.nonneg]
  have hh := h.budget.clear
  have hg := hh.pos
  have ha := h.herm t
  have hp : g ≤ spacing A := (show g ≤ 2*g by linarith).trans
    (hU.clear hh ha h.start h.total h.error.le h.relative h.scalar ht ht')
  obtain ⟨G,hf,hG⟩ := low3_spec ha
  have he : low3 H = band F := low3_eq hh.herm h.budget.basis
    (by linarith [hh.gap,hh.width])
  have hd := hU.close h.budget.tol.le ht'
  rw [he,hG] at hd
  have hx := moved_filter h.budget h.pace h.weak ht ht' hmv hd ha hf hp (h.low t ht ht') h.layer h.size
  have hk := sum_herm h.layer
  obtain ⟨h₁,h₂,h₃⟩ := finite_bounds K (∑ p, T p) hg ht ht'
  obtain ⟨hs,hz⟩ := hm.transport hh.dim hg ha hf hG hk hp h₁ h₂ h₃
  have hj := generator_skew A G g hk
  have hy := hU.advance hm.nonneg (exp_unit hj _) (ha.add (hk.smul (star_trivial u))) ha
    (channel_herm A G g hk) hs hz hx
  have hm' := hmv.next h.pace.pos hj ((h.high t ht ht').sum_anti hf h.body) hm.nonneg
  rw [Carried,show ramp K T (t+u) = A+u • (∑ p, T p) by
    simp only [A,ramp,add_smul,add_assoc]]
  exact ⟨_,hy,hm'⟩

end Segment

end FinalStep
end Kitaev
