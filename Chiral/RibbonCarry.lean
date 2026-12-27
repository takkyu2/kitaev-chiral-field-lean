module

public import Chiral.RibbonJoint
public import Chiral.RibbonUnitary

/-!
# One pair of spin matrices for all inverse powers of system size
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Continuation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {c : Triad (Space L)} {U : Obs L} {C : ℕ → ℝ}

theorem Action.dressed (h : Action a c X Y ε) (hc : Basis3 P c)
    (hu : U ∈ unitary (Obs L)) :
    Action a (fun i => act U (c i)) A B (ε + ‖dress U X-A‖ + ‖dress U Y-B‖) := by
  have hx : ε + ‖dress U X-A‖ ≤ ε + ‖dress U X-A‖ + ‖dress U Y-B‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hy : ε + ‖dress U Y-B‖ ≤ ε + ‖dress U X-A‖ + ‖dress U Y-B‖ :=
    add_le_add (le_add_of_nonneg_right (norm_nonneg _)) le_rfl
  refine ⟨(compare_move (hc.normal _) hu A h.sign₀).trans hx,
    (compare_move (hc.normal _) hu A h.sign₁).trans hx,?_,
    (compare_move (hc.normal _) hu B h.send₀).trans hy,
    (compare_move (hc.normal _) hu B h.send₁).trans hy,?_⟩
  · have ht := h.sign₂
    rw [← sub_neg_eq_add] at ht
    simpa only [map_neg,sub_neg_eq_add] using
      (compare_move (hc.normal _) hu A ht).trans hx
  have ht := h.send₂
  rw [← sub_zero (act Y _)] at ht
  simpa only [map_zero,sub_zero] using
    (compare_move (hc.normal _) hu B ht).trans hy

theorem StripPair.carry (h : StripPair a c r ε X Y) (hc : Basis3 P c)
    (hu : U ∈ unitary (Obs L)) (hd : LocalMap (star U) C)
    (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    ∃ A B δ, StripPair a (fun i => act U (c i)) (r+n) (ε+δ) A B ∧
      0 ≤ δ ∧ ∀ k : ℕ, δ * ((n:ℝ)+1)^k ≤ 8 * (L:ℝ)^2 * C k := by
  obtain ⟨A,hA,ha,ha',h₁⟩ := h.stripX.dressed h.hermX h.normX hu hd hC n
  obtain ⟨B,hB,hb,hb',h₂⟩ := h.stripY.dressed h.hermY h.normY hu hd hC n
  refine ⟨A,B,‖dress U X-A‖+‖dress U Y-B‖,⟨?_,hA,hB,ha,hb,ha',hb'⟩,by positivity,fun k => ?_⟩
  · rw [← add_assoc]
    exact h.toAction.dressed hc hu
  rw [add_mul]
  linarith only [h₁ k,h₂ k]

omit [NeZero L] in
theorem Scales.rapid (h : Scales L n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : ∀ k, 0 ≤ C k)
    (hh : ∀ k : ℕ, δ * ((n:ℝ)+1)^k ≤ 8 * (L:ℝ)^2 * C k) (k : ℕ) :
    (ε+δ)*((L:ℝ)+1)^k ≤ ε*((n:ℝ)+1)^(2*k) + 8*C (4+2*k) := by
  have he : ((L:ℝ)+1)^k ≤ ((n:ℝ)+1)^(2*k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h.volume _
  refine (mul_le_mul_of_nonneg_left he (add_nonneg hε hδ)).trans ?_
  rw [add_mul]
  apply add_le_add le_rfl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1)^4)
  rw [mul_left_comm,← pow_add]
  apply (hh _).trans
  have hh' := pow_le_pow_left₀ (by positivity) h.side 2
  rw [← pow_mul] at hh'
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 8))
    (hC _)).trans_eq (by ring)

end Ribbon
end Kitaev
