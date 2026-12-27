module

public import Chiral.PlaneMoves

/-!
# Representatives for the parity span and cancellation of doubled letters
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


def Allowed (l : List Letter) := (∃ i, l = onsite i) ∨ (∃ r a, l = edge r a)

theorem code_nil : code [] = 0 := rfl
theorem code_cons (x : Letter) (l : List Letter) : code (x::l) = bit x + code l := rfl
theorem code_append (u v : List Letter) : code (u++v) = code u+code v := by
  simp [code]

theorem code_same (u : List Letter) : code u+code u = 0 := by
  ext x; simp only [Finsupp.add_apply,Finsupp.zero_apply,cancel]

theorem code_off {x : Letter} (h : x ∉ u) : code u x = 0 := by
  induction u with
  | nil => rfl
  | cons y l ih =>
    rw [List.mem_cons,not_or] at h
    rw [code_cons,Finsupp.add_apply,ih h.2,add_zero]
    exact Finsupp.single_eq_of_ne h.1

theorem match_head {x : Letter} (h : code (x::u) = 0) :
    ∃ s t : List Letter, u = s++x::t := by
  apply List.append_of_mem
  by_contra hn
  have hv := DFunLike.congr_fun h x
  rw [code_cons,Finsupp.add_apply,code_off hn,bit,Finsupp.single_eq_same,
    Finsupp.zero_apply,add_zero] at hv
  exact one_ne_zero hv

theorem generate {v : Bits} (h : v ∈ moves) :
    ∃ l : List (List Letter), (∀ u ∈ l, Allowed u) ∧ v = code l.flatten := by
  unfold moves at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i,rfl⟩|⟨r,a,rfl⟩
    · exact ⟨[onsite i],by simpa using (show Allowed (onsite i) from Or.inl ⟨i,rfl⟩),by simp⟩
    exact ⟨[edge r a],by simpa using (show Allowed (edge r a) from Or.inr ⟨r,a,rfl⟩),by simp⟩
  | zero => exact ⟨[],by simp,rfl⟩
  | add x y hx hy ih ik =>
    obtain ⟨s,hs,rfl⟩ := ih
    obtain ⟨t,ht,rfl⟩ := ik
    refine ⟨s++t,fun z hz => (List.mem_append.mp hz).elim (hs z) (ht z),?_⟩
    rw [List.flatten_append,code_append]
  | smul c x hx ih =>
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl|rfl
    · exact ⟨[],by simp,by rw [zero_smul]; rfl⟩
    rwa [one_smul]

end PlaneSpin
end Kitaev
