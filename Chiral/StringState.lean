module

public import Chiral.Triplet

/-!
# The even two-point function in every state of the band
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}

variable {V : Symbol}

theorem triplet.any_state (ht : triplet U F V) (hr : InBand F R) :
    ∃ (w : Fin 3 → ℂ) (t : Fin 3 → Bool → ℂ),
      (∑ a, w a) = 1 ∧ (∀ a, 0 ≤ w a ∧ ‖w a‖ ≤ 1) ∧ (∀ a b, ‖t a b‖ = 1) ∧
      ∀ i j, covariance U R i j =
        ∑ a, w a * bundle (waveBasis L (t a)) (samples L (t a) V) i j := by
  obtain ⟨P,t,hs,_,hp,hc⟩ := ht
  refine ⟨fun a => mean R (P a),t,?_,?_,fun a b => ((hp a).2.2.2.1 b).1,?_⟩
  · rw [← mean_sum,hs,mean_comm,mean,hr.2,hr.1.2]
  · intro a
    have ha := (hp a).1
    refine ⟨?_,(norm_mean_le hr.1 _).trans (Swap.proj_norm ha)⟩
    have h := (hr.1.1.mul_mul_conjTranspose_same (P a)).trace_nonneg
    rw [show (P a)ᴴ = P a from ha.isSelfAdjoint,trace_mul_cycle,ha.isIdempotentElem.eq,
      trace_mul_comm] at h
    exact h
  intro i j
  let X := star (carried U j) * carried U i
  have he : band F * X * band F = ∑ a, mean (P a) X • P a := by
    rw [← hs,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,Finset.sum_eq_single a]
    · exact Swap.pure_compress (hp a).1 (hp a).2.1 X
    · exact fun b _ h => (hc a b h.symm).2 _ _
    simp
  change (2:ℂ)⁻¹ * mean R X = _
  rw [← hr.1.compress (band_hermitian F) hr.2 X,he,mean_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (hp a).2.2.2.2.2,mean_smul]
  change _ = mean R (P a) * ((2:ℂ)⁻¹ * mean (P a) X)
  ring

end Effective
end Kitaev
