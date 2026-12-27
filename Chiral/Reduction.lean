module

public import Chiral.GradFlow
public import Chiral.Charge

/-!
# Reduction on a support through one-particle columns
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

structure Window (C : n → Op d) (J Z F : Op d) (G : Op n) (I : Finset n) (b : ℝ) : Prop
    extends Fibre C J Z F where
  herm : star G = G
  symm : Gᵀ = G
  fixed : star (rotate (first C) (second C J) G) * (F ⊗ₖ F) = F ⊗ₖ F
  columns : ∃ B, Nuclear B b ∧ ∀ i j, j ∈ I → B i j = masker G i j

structure Test (C : n → Op d) (J Z : Op d) (I : Finset n) (e : Bit) (X : Op d) : Prop where
  parity : Cross J X e
  sector : Z * X * Z = X
  small : Small C I e X

variable {I : Finset n} {a b : ℝ}

theorem Test.shrink (h : Fibre C J Z F) (hx : Test C J Z I e X)
    (u : n → ℂ) : Test C J Z I (1+e) (contract C u e X) :=
  ⟨contract_parity h.gen hx.parity _,h.contract_stay hx.sector _ _,hx.small.contracts h.gen _⟩

theorem Window.nn (h : Window C J Z F G I b) : 0 ≤ b := by
  obtain ⟨_,hb,-⟩ := h.columns
  exact hb.nn

theorem Window.unit (h : Window C J Z F G I b) :
    rotate (first C) (second C J) G ∈ unitary _ := flow_unit (mix_star h.pair h.herm h.symm) _

theorem Window.norm (h : Window C J Z F G I b) (X : Op d) :
    ‖filter C J F G X‖ ≤ ‖X‖ := channel_norm h.atom h.unit _

theorem Window.preserves (h : Window C J Z F G I b) (X : Op d) :
    mean F (filter C J F G X) = mean F X := channel_mean h.atom h.fixed _

theorem Window.back (h : Window C J Z F G I b) :
    EvenOp (first C) (second C J) (star (rotate (first C) (second C J) G)) := by
  rw [rotate,flow_star (mix_star h.pair h.herm h.symm)]
  exact (mix_even _ _ _).exp _

theorem Window.reduction [Nonempty d] (h : Window C J Z F G I b) (hx : Test C J Z I e X)
    (ha : 0 ≤ a) (hc : ∀ v, ‖filter C J F G (contract C v e X)‖ ≤ a*length v) :
    ‖filter C J F G X - mean F X • Z‖ ≤ 2*b*a := by
  obtain ⟨B,hb,he⟩ := h.columns
  have hw : EvenOp (first C) (second C J) (rotate (first C) (second C J) G) :=
    (mix_even _ _ _).exp _
  rw [← h.preserves X]
  refine h.oscillation (h.charge hw h.back hx.parity) (h.stay hw h.back hx.sector) hb ha
    (f := fun j => filter C J F G (grad (C j) e X)) ?_ ?_
  · intro v
    simpa only [evalRow,contract,map_sum,map_smul] using hc v
  intro i
  rw [h.grad_filter h.herm h.symm hx.parity]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ I
  · rw [he i j hj]
  simp [grad_zero.mpr (hx.small j hj)]

omit [Fintype n] [DecidableEq n] in
theorem graded_legs (hg : Graded C J) : Legs C :=
  ⟨fun i => (hg.gen i).unit,fun i j hij => by rw [(hg.gen i).herm.star_eq,(hg.gen j).herm.star_eq,
     hg.skew i j hij]⟩

theorem Window.first_order [Nonempty d] (h : Window C J Z F G I b)
    (hx : Test C J Z I e X) :
    ‖filter C J F G X - mean F X • Z‖ ≤ 8*b*‖X‖ := by
  rw [show 8*b*‖X‖ = 2*b*(4*‖X‖) by ring]
  exact h.reduction hx (by positivity) fun v => (h.norm _).trans
    ((contract_norm (graded_legs h.gen) v _ _).trans_eq (by ring))

theorem Window.second_order [Nonempty d] (h : Window C J Z F G I b)
    (hx : Test C J Z I 0 X) :
    ‖filter C J F G X - mean F X • Z‖ ≤ 64*b^2*‖X‖ := by
  have hb := h.nn
  rw [show 64*b^2*‖X‖ = 2*b*(8*b*(4*‖X‖)) by ring]
  refine h.reduction hx (by positivity) fun v => ?_
  have hv := hx.shrink h.toFibre v
  rw [add_zero] at hv
  have hh := h.first_order hv
  rw [h.odd hv.parity,zero_smul,sub_zero] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (contract_norm (graded_legs h.gen) v _ _)
    (by positivity : 0 ≤ 8*b)).trans_eq (by ring))

end Soft
end Kitaev
