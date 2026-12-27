module

public import Chiral.Marked

/-!
# Keeping the cost of discarded directions linear under one more differentiation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

variable {Q : (n → ℂ) → Prop} {I : Finset n} {a b c r s m : ℝ}

structure Selected (C : n → Op d) (J Z F : Op d) (G : Op n) (I : Finset n)
    (Q : (n → ℂ) → Prop) (b r : ℝ) : Prop extends Fibre C J Z F where
  herm : star G = G
  symm : Gᵀ = G
  fixed : star (rotate (first C) (second C J) G) * (F ⊗ₖ F) = F ⊗ₖ F
  split : ∃ B E : Op n, Leading Q B b ∧ Nuclear E r ∧ ∀ i j, j ∈ I → (B+E) i j = masker G i j

theorem Selected.window (h : Selected C J Z F G I Q b r) : Window C J Z F G I (b+r) := by
  obtain ⟨B,E,hb,hr,he⟩ := h.split
  exact ⟨h.toFibre,h.herm,h.symm,h.fixed,B+E,hb.cost.add hr,he⟩

theorem Selected.nn (h : Selected C J Z F G I Q b r) : 0 ≤ b ∧ 0 ≤ r := by
  obtain ⟨_,_,hb,hr,-⟩ := h.split
  exact ⟨hb.cost.nn,hr.nn⟩

theorem Selected.reduction [Nonempty d] (h : Selected C J Z F G I Q b r)
    (hx : Test C J Z I e X)
    (ha : 0 ≤ a) (hc : ∀ v, Q v → ‖filter C J F G (contract C v e X)‖ ≤ a*length v)
    (hd : 0 ≤ c) (hk : ∀ v, ‖filter C J F G (contract C v e X)‖ ≤ c*length v) :
    ‖filter C J F G X - mean F X • Z‖ ≤ 2*(b*a+r*c) := by
  obtain ⟨B,E,hb,hr,he⟩ := h.split
  have hw : EvenOp (first C) (second C J) (rotate (first C) (second C J) G) :=
    (mix_even _ _ _).exp _
  have hp : Cross J (filter C J F G X) e := h.charge hw h.window.back hx.parity
  have hz := h.stay hw h.window.back hx.sector
  rw [← h.window.preserves X]
  apply (h.displacement hz).trans
  refine mul_le_mul (by linarith [Real.pi_lt_four]) (rotor_split h.gen hp hb hr ha
    hd (f := fun j => filter C J F G (grad (C j) e X)) ?_ ?_ ?_)
    (norm_nonneg _) (by norm_num)
  · intro v hv
    simpa only [evalRow,contract,map_sum,map_smul] using hc v hv
  · intro v
    simpa only [evalRow,contract,map_sum,map_smul] using hk v
  intro i
  change grad _ _ (filter C J F G X) = _
  rw [h.grad_filter h.herm h.symm hx.parity]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ I
  · rw [he i j hj]
  simp [grad_zero.mpr (hx.small j hj)]

def Nodal (C : n → Op d) (F X : Op d) (Q : (n → ℂ) → Prop) (m : ℝ) :=
  ∀ v, Q v → ∀ w, Q w → ‖mean F (contract C w 1 (contract C v 0 X))‖ ≤ m * length v * length w

theorem Selected.two [Nonempty d] (h : Selected C J Z F G I Q b r)
    (hx : Test C J Z I 0 X) (hn : Nodal C F X Q m)
    {v w : n → ℂ} (hv : Q v) (hw : Q w) :
    ‖filter C J F G (contract C w 1 (contract C v 0 X))‖ ≤
      (1024*(b+r)^2*‖X‖+m)*length v*length w := by
  have h₁ := hx.shrink h.toFibre v
  rw [add_zero] at h₁
  have h₂ := h₁.shrink h.toFibre w
  rw [bit_pair] at h₂
  apply (norm_le_norm_sub_add _ (mean F (contract C w 1 (contract C v 0 X)) • Z)).trans
  apply (add_le_add (h.window.second_order h₂) (le_of_eq (norm_smul _ _))).trans
  have hc := graded_legs h.gen
  have h₃ := (contract_norm hc w 1 (contract C v 0 X)).trans
    (mul_le_mul_of_nonneg_left (contract_norm hc v _ _) (mul_nonneg (by norm_num) (length_nonneg w)))
  exact (add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 64*(b+r)^2))
    ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm h.proj)).trans
      (hn _ hv _ hw))).trans_eq (by ring)

theorem Selected.sharpen [Nonempty d] (h : Selected C J Z F G I Q b r)
    (hx : Test C J Z I 0 X) (hn : Nodal C F X Q m) (hm : 0 ≤ m)
    (v : n → ℂ) (hv : Q v) :
    ‖filter C J F G (contract C v 0 X)‖ ≤
      2*(b*(1024*(b+r)^2*‖X‖+m)+r*(16*‖X‖))*length v := by
  have h₁ := hx.shrink h.toFibre v
  rw [add_zero] at h₁
  have h₂ := h.reduction h₁ (mul_nonneg (by positivity : 0 ≤ 1024*(b+r)^2*‖X‖+m)
    (length_nonneg v)) (fun _ hw => h.two hx hn hv hw)
    (by positivity : 0 ≤ 4*‖contract C v 0 X‖) (fun w => (h.window.norm _).trans
      ((contract_norm (graded_legs h.gen) w _ _).trans_eq (by ring)))
  rw [h.odd h₁.parity,zero_smul,sub_zero] at h₂
  apply h₂.trans
  have hr := h.nn.2
  have hc := contract_norm (graded_legs h.gen) v 0 X
  apply le_trans (b := 2*(b*((1024*(b+r)^2*‖X‖+m)*length v)+r*(4*(4*length v*‖X‖))))
  · gcongr
  exact le_of_eq (by ring)

/-- The high-order term, the nodal quadratic error and the cost of the discarded
columns occur separately. No Wick or Clifford expansion of the observable. -/
theorem Selected.fourth_order [Nonempty d] (h : Selected C J Z F G I Q b r)
    (hx : Test C J Z I 0 X) (hn : Nodal C F X Q m) (hm : 0 ≤ m) :
    ‖filter C J F G X - mean F X • Z‖ ≤
      4096*b^2*(b+r)^2*‖X‖ + 4*b^2*m + (128*b+64*r)*r*‖X‖ := by
  obtain ⟨hb,hr⟩ := h.nn
  exact (h.reduction hx (a := 2*(b*(1024*(b+r)^2*‖X‖+m)+r*(16*‖X‖))) (by positivity) (h.sharpen hx hn hm)
    (by positivity : 0 ≤ 32*(b+r)*‖X‖) (fun v => by
      have h₁ := hx.shrink h.toFibre v
      rw [add_zero] at h₁
      have hh := h.window.first_order h₁
      rw [h.odd h₁.parity,zero_smul,sub_zero] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (contract_norm (graded_legs h.gen) v _ _)
        (by positivity : 0 ≤ 8*(b+r))).trans_eq (by ring)))).trans_eq (by ring)

end Soft
end Kitaev
