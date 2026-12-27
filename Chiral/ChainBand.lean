module

public import Chiral.LinkBand

/-!
# Exact consistent transport on any finite set of interpolation times
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}
variable {M : unitInterval → Obs L} {A : unitInterval → Obs L} {i j : unitInterval}

def Chain (M A : unitInterval → Obs L) (f : ℕ → ℝ) (b : ℝ) (S : Finset unitInterval) :=
  A 0 = 1 ∧ (∀ i, A i ∈ unitary (Obs L)) ∧
    (∀ i ∈ S, M i = dress (A i) (M 0)) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≤ j → Control (A j*star (A i)) f b ((j:ℝ)-i)

def Steps (M : unitInterval → Obs L) (f : ℕ → ℝ) (b : ℝ) :=
  ∀ i j : unitInterval, i ≤ j →
    ∃ U, Control U f b ((j:ℝ)-i) ∧ M j = dress U (M i)

theorem self_control (h : U ∈ unitary (Obs L)) (f : ℕ → ℝ) (b t : ℝ) :
    Control (U*star U) f b (t-t) := by
  rw [h.2,sub_self]; exact Control.one _ _ _

theorem Chain.extend {S : Finset unitInterval} (h : Chain M A f b S)
    (hi : 0 ∈ S) (hs : Steps M f b) (j : unitInterval) (hj : ∀ i ∈ S, i ≤ j) :
    ∃ B, Chain M B f b (insert j S) := by
  classical
  let k := S.max' ⟨0,hi⟩
  have hk : k ∈ S := Finset.max'_mem _ _
  have hm (i : unitInterval) (hi : i ∈ S) : i ≤ k := Finset.le_max' S i hi
  have hkj := hj k hk
  rcases hkj.eq_or_lt with he|he
  · rw [← he,Finset.insert_eq_of_mem hk]; exact ⟨A,h⟩
  obtain ⟨h₀,hA,heq,hpair⟩ := h
  obtain ⟨V,hv,hV⟩ := hs k j hkj
  let B (i : unitInterval) := if i ≤ k then A i else V*A k
  have hb (i) (hi : i ∈ S) : B i = A i := ite_eq_left (hm i hi)
  have hb' : B j = V*A k := ite_eq_right he.not_ge
  have hB (i) : B i ∈ unitary (Obs L) := by
    unfold B
    split
    · exact hA _
    exact (unitary _).mul_mem hv.unit (hA _)
  refine ⟨B,(hb _ hi).trans h₀,hB,?_,?_⟩
  · intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl|hi'
    · rw [hb',compose,← heq k hk,hV]
    rw [hb i hi',← heq i hi']
  intro i hstart l hstop hil
  rcases Finset.mem_insert.mp hstart with rfl|hi'
  · have hl' : l = i := le_antisymm (by
      rcases Finset.mem_insert.mp hstop with hh|hh
      · exact hh.le
      exact hj l hh) hil
    rw [hl']; exact self_control (hB _) _ _ _
  rw [hb i hi']
  rcases Finset.mem_insert.mp hstop with rfl|hl
  · rw [hb',mul_assoc]
    have hh := (hpair i hi' k hk (hm i hi')).trans hv
    rw [show (k:ℝ)-i+((l:ℝ)-k) = (l:ℝ)-i by ring] at hh
    exact hh
  rw [hb l hl]
  exact hpair i hi' l hl hil

theorem Steps.chain (hs : Steps M f b) (S : Finset unitInterval) :
    ∃ A, Chain M A f b (insert 0 S) := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => 1,rfl,fun _ => OneMemClass.one_mem _,?_,?_⟩
    · simp [dress]
    intro i hi j hj _
    simp only [Finset.mem_insert,Finset.notMem_empty,or_false] at hi hj
    rw [hi,hj]
    exact self_control (OneMemClass.one_mem _) _ _ _
  | insert j S hj ih =>
    obtain ⟨A,hA⟩ := ih
    rw [Finset.insert_comm]
    apply hA.extend (Finset.mem_insert_self _ _) hs
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact j.2.1
    exact (hj i hi).le

end Continuation
end Kitaev
