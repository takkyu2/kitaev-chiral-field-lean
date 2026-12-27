module

public import Chiral.PlaneEmbed

/-!
# Detection by a finite-volume product of faces
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter
open scoped MatrixOrder

variable {i j : Strip} {p q : Tile} {a b : Axis} {z w : ℂ}
variable {u v l : List Letter}


theorem extend_pick (l : List Letter) (f : Tile → Bit) :
    ∀ᶠ t in large, ∃ m : Cell t.side → Bit,
      ∀ x ∈ l, charge m (t.site x.1) x.2 = pick f x := by
  classical
  let S := (l.map fun x => (faces x).1).toFinset ∪ (l.map fun x => (faces x).2).toFinset
  have h : ∀ᶠ t in large, ∀ p ∈ S, ∀ q ∈ S, t.face p = t.face q → p = q :=
    (eventually_all_finset S).mpr fun p _ => (eventually_all_finset S).mpr fun q _ => face_exact p q
  filter_upwards [h] with t ht
  let m (r : Cell t.side) :=
    if h : ∃ p ∈ S, t.face p = r then f h.choose else 0
  have hm (p) (hp : p ∈ S) : m (t.face p) = f p := by
    have hh : ∃ q ∈ S, t.face q = t.face p := ⟨p,hp,rfl⟩
    unfold m
    rw [dite_eq_left hh,ht _ hh.choose_spec.1 p hp hh.choose_spec.2]
  refine ⟨m,fun x hx => ?_⟩
  rw [View.charge_pick,pick,pick,Function.comp_apply,Function.comp_apply]
  rw [hm _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))),
    hm _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)))]

theorem charged_word (h : code l ∉ moves) :
    ∀ᶠ t in large, flat t.side * t.op l * flat t.side = 0 := by
  obtain ⟨f,hf⟩ := detected h
  filter_upwards [extend_pick l f] with t ht
  obtain ⟨m,hm⟩ := ht
  apply mask_kill (m := m)
  apply Cross.symm
  rw [← hf]
  apply cross_word (f := t.atom)
  intro x hx
  rw [← hm x hx]
  exact (spin_mask _ _ _).symm

end PlaneSpin
end Kitaev
