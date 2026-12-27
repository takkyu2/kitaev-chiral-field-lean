module

public import Chiral.MeanTail

/-!
# A relative estimate for the sum of dressed, filtered derivatives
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

structure LocalControl (H : Obs L) (F : Frame (Space L)) (g a b c ε v : ℝ) : Prop where
  clear : Clear H g
  basis : Diagonalizes H F
  size : 1 ≤ v
  tol : 0 < ε
  compress : 24*ε*(L:ℝ)^6 ≤ 1
  small : (L:ℝ)^2*(12*ε*a) ≤ c
  moment : ∃ s : ℕ, v^12 ≤ ε*((s:ℝ)+1)^12 ∧ ∀ p : Cell L, Indist (band F) (p,false) s ε
  stability : ∃ N : ℕ, AdmitsLoss H N g ∧ v ≤ (N:ℝ)^8/g ∧ lossFactor (4*a) g N ≤ b

theorem LocalControl.sum (h : LocalControl H F g a b c ε v)
    (hq : IsStarProjection Q) (hd : ‖band F-Q‖ ≤ ε)
    (hh : ∀ p, (T p).IsHermitian) (ht : ∀ p, Envelope p 12 (T p) a v)
    (ho : ∀ p, (1-Q)*T p*Q = 0) : Control H (∑ p, T p) b c := by
  obtain ⟨s,hs,hi⟩ := h.moment
  choose r hr hm using fun p => remove_mean (hi p) h.tol.le hs (ht p) (hh p) hq (ho p) hd
  choose W hw hk he hz using fun p => clip_layer h.basis h.clear (hh p) (ht p) h.size (hr p)
    (hm p) h.compress
  obtain ⟨N,hn,hv,hb⟩ := h.stability
  have ha := (ht 0).nn
  have hp := hn W (4*a) (by positivity) hw (fun p =>
    ((he p).mono (zero_le_one.trans h.size) le_rfl hv).tail) (fun p => (he p).norm) hk
  have hu := hp.mono (smul_le_smul_of_nonneg_right hb (first_lower h.clear.herm))
  let R (p : Cell L) := T p-r p • (1:Obs L)-W p
  have hs : ‖∑ p, R p‖ ≤ c := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun p _ => hz p)).trans
    simpa only [Finset.card_univ,Cell,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul,sq] using h.small
  have hx : (∑ p, R p).IsHermitian := sum_herm (fun p =>
    ((hh p).sub (isHermitian_one.smul (star_trivial (r p)))).sub (hw p))
  refine ⟨∑ p, r p,?_⟩
  have hy := hu.add (Bounds.of_norm hx hs)
  simp only [R,Finset.sum_sub_distrib,← Finset.sum_smul] at hy
  convert hy using 1
  abel

end FinalStep
end Kitaev
