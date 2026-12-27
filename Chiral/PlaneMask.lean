module

public import Chiral.PlaneMoves

/-!
# Integrating the mask on the plane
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


theorem potential (X Y : ℤ → ℤ → Bit)
    (h : ∀ a b, X a b + Y a b = X (a-1) b + Y a (b-1)) :
    ∃ m : ℤ → ℤ → Bit, (∀ a b, m a b + m a (b-1) = X a b) ∧
      ∀ a b, m a b + m (a-1) b = Y a b := by
  obtain ⟨k,_,hk⟩ := step_fn (fun a => Y a 0) 0
  choose m hm he using fun a => step_fn (X a) (k a)
  refine ⟨m,he,?_⟩
  intro a b
  let g (n) := m a n+m (a-1) n + Y a n
  have h0 : g 0 = 0 := by unfold g; rw [hm,hm,hk,cancel]
  have ht (n) : g n + g (n-1) = 0 := by
    unfold g
    rw [show m a n+m (a-1) n+Y a n+(m a (n-1)+m (a-1) (n-1)+Y a (n-1)) =
      m a n+m a (n-1)+Y a n+(m (a-1) n+m (a-1) (n-1)+Y a (n-1)) by abel,
      he,he,h,cancel]
  exact add_right_cancel ((by_steps g ht h0 b).trans (cancel _).symm)

def FlatData (F : Letter → Bit) : Prop :=
  (∀ i, F (i,0)+F (i,1)+F (i,2) = 0) ∧
  ∀ r a, F ((r,false),a)+F ((r+shift a,true),a) = 0

theorem FlatData.plane {F : Letter → Bit} (h : FlatData F) :
    ∃ m, F = pick m := by
  have hv (i : Strip) : F (i,0)+F (i,1) = F (i,2) :=
    add_right_cancel ((h.1 i).trans (cancel _).symm)
  have hs (r : Tile) (a : Axis) : F ((r-shift a,false),a) = F ((r,true),a) := by
    have hu := h.2 (r-shift a) a
    rw [sub_add_cancel] at hu
    exact add_right_cancel (hu.trans (cancel _).symm)
  have hc (r : Tile) : F ((r,false),0)+F ((r,false),1) =
      F ((r-(1,0),false),0)+F ((r-(0,1),false),1) := by
    rw [hv,← show shift 0 = (1,0) from rfl,← show shift 1 = (0,1) from rfl,hs,hs,hv,
      ← hs r 2,show shift 2 = 0 from rfl,sub_zero]
  obtain ⟨m,hx,hy⟩ := potential (fun a b => F (((a,b),false),0))
    (fun a b => F (((a,b),false),1)) (by
      intro a b
      simpa using hc (a,b))
  let M (r : Tile) := m r.1 r.2
  have he (r : Tile) (a : Axis) : F ((r,false),a) = M (corners r a).1 + M (corners r a).2 := by
    rcases r with ⟨i,j⟩
    fin_cases a
    · simpa [corners,M] using (hx i j).symm
    · simpa [corners,M] using (hy i j).symm
    change F (((i,j),false),2) = M (corners (i,j) 2).1 + M (corners (i,j) 2).2
    rw [← hv,← hx,← hy]
    simp [corners,M]
    rw [show m i j+m i (j-1)+(m i j+m (i-1) j) =
      m i j+m i j+(m (i-1) j+m i (j-1)) by abel,cancel,zero_add]
  refine ⟨M,?_⟩
  funext ⟨⟨r,b⟩,a⟩
  cases b
  · exact he r a
  rw [← hs]; exact he _ _

theorem detected (h : code l ∉ moves) :
    ∃ m : Tile → Bit, (l.map (pick m)).sum = 1 := by
  obtain ⟨φ,hφ,hM⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hf (v) (hv : v ∈ moves) : φ v = 0 := by
    rw [← Submodule.mem_bot (R := Bit),← hM]
    exact ⟨v,hv,rfl⟩
  let F (x : Letter) := φ (bit x)
  have hp (s : List Letter) : φ (code s) = (s.map F).sum := by
    simp [code,F,map_list_sum,List.map_map,Function.comp_def]
  have ht : FlatData F := by
    constructor
    · intro i
      simpa [hp,onsite,add_assoc] using hf (code (onsite i)) (Submodule.subset_span (Or.inl ⟨i,rfl⟩))
    intro r a
    simpa [hp,edge] using hf (code (edge r a)) (Submodule.subset_span (Or.inr ⟨r,a,rfl⟩))
  obtain ⟨m,hm⟩ := ht.plane
  rw [hp,hm] at hφ
  exact ⟨m,(show ∀ x : Bit, x ≠ 0 → x = 1 by decide) _ hφ⟩

end PlaneSpin
end Kitaev
