module

public import Chiral.ChargeLine

/-!
# Zero boundary for three distinct dual edges forces one spin center
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled

variable {L : ℕ} {a b c : Axis}

def foot (i : Site L) (a : Axis) := if i.2 then i.1-offset L a else i.1

theorem foot_unique (hL : 2 ≤ L) (hab : a ≠ b)
    {i j : Site L} (ha : foot i a = foot j a) (hb : foot i b = foot j b) : i = j := by
  have hn : offset L a ≠ offset L b := by
    intro he
    have hi : nbr ((0:Cell L),false) a = nbr (0,false) b := by simp [nbr,he]
    exact hab (nbr_inj hL _ hi)
  obtain ⟨r,u⟩ := i
  obtain ⟨s,v⟩ := j
  cases u <;> cases v <;> simp only [foot,Bool.false_eq_true,ite_false,ite_true] at ha hb
  · rw [ha]
  · exact (hn (sub_right_inj.mp (ha.symm.trans hb))).elim
  · exact (hn (sub_right_inj.mp (ha.trans hb.symm))).elim
  rw [sub_left_inj.mp ha]

theorem edge_cycle (hd : distinct a b c) (f : Axis → Bit) :
    f a + f b + f c = f 0 + f 1 + f 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [distinct] at hd <;> change
    _ = f ⟨0,by decide⟩ + f ⟨1,by decide⟩ + f ⟨2,by decide⟩ <;> abel

theorem center_012 (hL : 2 < L) (u : Axis → Cell L)
    (h : ∀ m, edgeGrade m 0 (u 0) + edgeGrade m 1 (u 1) + edgeGrade m 2 (u 2) = 0) :
    ∃ i : Site L, ∀ a, foot i a = u a := by
  rcases triangle hL h with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine ⟨(u 2,false),?_⟩
    intro a
    fin_cases a
    · exact ha.symm
    · exact hb.symm
    rfl
  refine ⟨(u 2,true),?_⟩
  intro a
  fin_cases a
  · exact ha.symm
  · exact hb.symm
  exact sub_zero (u 2)

theorem center (hL : 2 < L) (hd : distinct a b c) {r s t : Cell L}
    (h : ∀ m, edgeGrade m a r + edgeGrade m b s + edgeGrade m c t = 0) :
    ∃ i : Site L, foot i a = r ∧ foot i b = s ∧ foot i c = t := by
  obtain ⟨hab,hac,hbc⟩ := of_decide_eq_true hd
  let u := fun p : Axis => if p = a then r else if p = b then s else t
  have hu : u a = r := by simp [u]
  have hv : u b = s := by simp [u,Ne.symm hab]
  have hw : u c = t := by simp [u,Ne.symm hac,Ne.symm hbc]
  have hh (m) := edge_cycle hd (fun p => edgeGrade m p (u p))
  simp only [hu,hv,hw,h] at hh
  obtain ⟨i,hi⟩ := center_012 hL u (fun m => (hh m).symm)
  exact ⟨i,(hi _).trans hu,(hi _).trans hv,(hi _).trans hw⟩

end Coupled
end Kitaev
