module

public import Chiral.Comparison

/-!
# Exchanging the two vacuum equations at a quarter turn
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open Real Majorana
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X R F W Z : Op d} {P Q : Op n} {ε : ℝ} {α : ℂ}

omit [DecidableEq n] in
theorem Pair.sector (h : Pair C D) (hz : Z * R = R)
    (hc : ∀ i, Commute Z (C i)) (hd : ∀ i, Commute Z (D i)) (t : ℝ) :
    Z * (star (flow (rotor C D) t) * R) = star (flow (rotor C D) t) * R := by
  have ht : Commute Z (flow (rotor C D) (-t)) :=
    (Commute.smul_right ((Commute.sum_right _ _ _ fun i _ =>
      (hc i).mul_right (hd i)).smul_right _) _).exp_right
  rw [flow_star h.skew,← mul_assoc,ht.eq,mul_assoc,hz]

omit [DecidableEq n] in
theorem Pair.exchange (h : Pair C D) (hd : EmptyRows D Q R) :
    EmptyRows C Q (star (flow (rotor C D) (π/2)) * R) := by
  let W := flow (rotor C D) (π/2)
  have he (i : n) : C i * star W = -(star W * D i) := by
    have hu := h.flow_D i (π/2)
    rw [Real.sin_pi_div_two,Real.cos_pi_div_two,zero_smul,one_smul,zero_sub,
      dress,star_star] at hu
    have hh : star W * D i * W = -C i := hu
    have hw : W * star W = 1 := (flow_unit h.skew _).2
    have hv := congrArg (· * star W) hh
    rw [mul_assoc,hw,mul_one,neg_mul] at hv
    rw [hv,neg_neg]
  intro i
  have ha : Majorana.row C Q i * star W = -(star W * Majorana.row D Q i) := by
    simp only [Majorana.row,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,he,
      smul_neg,Finset.sum_neg_distrib]
  rw [← mul_assoc,ha,neg_mul,mul_assoc,hd i,mul_zero,neg_zero]

theorem end_mean (hw : W ∈ unitary (Op d)) (hr : State R)
    (hf : F.IsHermitian) (hF : F * (star W * R) = star W * R) (hX : F * X * F = α • F) :
    mean R (dress W X) = α := by
  have hs : State (dress (star W) R) := by
    rw [dress,star_star]
    exact ⟨hr.1.conjTranspose_mul_mul_same W,by rw [trace_mul_cycle,hw.2,one_mul,hr.2]⟩
  have he : F * dress (star W) R = dress (star W) R := by
    rw [dress,← mul_assoc,hF]
  have he' : mean R (dress W X) = mean (dress (star W) R) X := by
    rw [mean,mean,dress,dress,star_star,← mul_assoc,← mul_assoc,trace_mul_cycle,
      ← mul_assoc]
  rw [he',← hs.compress hf he,hX,mean_smul,mean,trace_mul_comm,he,hs.2,mul_one]

theorem Pair.local_bound (h : Pair C D) (hx : ∀ j, Commute (D j) X)
    (hp : Polar P) (hq : Polar Q) (hr : State R)
    (hc : EmptyRows C P R) (hd : EmptyRows D Q R) (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) (hz : Z * R = R) (hzc : ∀ i, Commute Z (C i)) (hzd : ∀ i, Commute Z (D i))
    (hf : F.IsHermitian) (hs : ∀ V, Z * V = V → EmptyRows C Q V → F * V = V)
    (hu : F * X * F = α • F) :
    ‖α - mean R X‖ ≤ 4 * (Fintype.card n:ℝ)^2 * ε * ‖X‖ := by
  have hh := h.compare hx hp hq hr hc hd he he'
  rwa [swept,end_mean (flow_unit h.skew _) hr hf
    (hs _ (h.sector hz hzc hzd _) (h.exchange hd)) hu] at hh

end Swap
end Kitaev
