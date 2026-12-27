module

public import Chiral.Split

/-!
# The three line projections of a dual edge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
variable {L : ℕ}

def edgeGrade (m : Cell L → Bit) (a : Axis) (r : Cell L) := charge m (r,false) a

def cutLine (L : ℕ) (p : Axis) (r : Cell L) := ![r.1,r.2,r.1+r.2] p

def stair {G : Type} [Sub G] [One G] (f : G → Bit) (p : G) := f p + f (p-1)

theorem stair_inj (hL : 2 < L) {r s : ZMod L}
    (h : ∀ f, stair f r + stair f s = 0) : r = s := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  by_contra hn
  have hm : r = s-1 := by
    by_contra he
    have hh := h (δ r)
    simp [stair,δ,hn,he,show r ≠ r-1 from fun h => one_ne_zero (by linear_combination h)] at hh
  have hu : s = r-1 := by
    by_contra he
    have hh := h (δ s)
    simp [stair,δ,Ne.symm hn,he,show s ≠ s-1 from fun h => one_ne_zero (by linear_combination h)] at hh
  have ha : ((2:ℕ) : ZMod L) = 0 := by
    rw [Nat.cast_ofNat,show (2:ZMod L) = (r-(s-1))+(s-(r-1)) by ring,
      sub_eq_zero.mpr hm,sub_eq_zero.mpr hu,add_zero]
  exact (not_le_of_gt hL) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp ha))

theorem line_grade (p a : Axis) (f : ZMod L → Bit) (r : Cell L) :
    edgeGrade (fun r => f (cutLine L p r)) a r =
      if p = a then 0 else stair f (cutLine L p r) := by
  fin_cases p <;> fin_cases a <;>
    simp [edgeGrade,charge,endpoints,cutLine,ex,ey,stair,sub_add_eq_add_sub,add_sub_assoc]
  exact add_comm _ _

theorem same_edge (hL : 2 < L) {a : Axis} {r s : Cell L}
    (h : ∀ m, edgeGrade m a r + edgeGrade m a s = 0) : r = s := by
  have he (p : Axis) (hp : p ≠ a) : cutLine L p r = cutLine L p s := by
    apply stair_inj hL
    intro f
    simpa only [line_grade,ite_eq_right hp] using h (fun r => f (cutLine L p r))
  fin_cases a
  · have h₁ : r.2 = s.2 := he 1 (by decide)
    have h₂ : r.1 + r.2 = s.1 + s.2 := he 2 (by decide)
    rw [h₁] at h₂
    exact Prod.ext (add_right_cancel h₂) h₁
  · have h₁ : r.1 = s.1 := he 0 (by decide)
    have h₂ : r.1 + r.2 = s.1 + s.2 := he 2 (by decide)
    rw [h₁] at h₂
    exact Prod.ext h₁ (add_left_cancel h₂)
  exact Prod.ext (he 0 (by decide)) (he 1 (by decide))

theorem three_lines (hL : 2 < L) {r s t : Cell L}
    (h : ∀ m, edgeGrade m 0 r + edgeGrade m 1 s + edgeGrade m 2 t = 0) :
    s.1 = t.1 ∧ r.2 = t.2 ∧ r.1+r.2 = s.1+s.2 := by
  have he (p : Axis) (f : ZMod L → Bit) := h (fun r => f (cutLine L p r))
  simp only [line_grade] at he
  refine ⟨stair_inj hL (fun f => ?_),stair_inj hL (fun f => ?_),stair_inj hL (fun f => ?_)⟩
  · simpa [cutLine] using he 0 f
  · simpa [cutLine] using he 1 f
  simpa [cutLine] using he 2 f

theorem triangle (hL : 2 < L) {r s t : Cell L}
    (h : ∀ m, edgeGrade m 0 r + edgeGrade m 1 s + edgeGrade m 2 t = 0) :
    (r = t ∧ s = t) ∨ (r = t-ex ∧ s = t-ey) := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨hs,hr,hu⟩ := three_lines hL h
  by_cases hv : r = t-ex
  · refine Or.inr ⟨hv,Prod.ext (by simpa [ey] using hs) ?_⟩
    have h₁ : r.1 = t.1-1 := congrArg Prod.fst hv
    change s.2 = t.2-1
    linear_combination h₁ + hr - hs - hu
  have hw : s = t := by
    by_contra hn
    have h₀ : t-ex ≠ r-ey := by
      intro he
      have he' : t.2-0 = r.2-1 := congrArg Prod.snd he
      exact one_ne_zero (by linear_combination he' + hr)
    have h₁ : t-ex ≠ s := by
      intro he
      have he' : t.1-1 = s.1 := congrArg Prod.fst he
      exact one_ne_zero (by linear_combination -he' - hs)
    have h₂ : t-ex ≠ s-ex := fun he => hn (sub_left_inj.mp he.symm)
    have h₃ : t-ex ≠ t-ey := by simp [ex,ey]
    have hc := h (δ (t-ex))
    change (δ (t-ex) (r-0) + δ (t-ex) (r-ey)) + (δ (t-ex) (s-0) + δ (t-ex) (s-ex)) +
      (δ (t-ex) (t-ex) + δ (t-ex) (t-ey)) = 0 at hc
    simp [δ,Ne.symm hv,h₀,h₁,h₂,h₃] at hc
  subst s
  rw [hr] at hu
  exact Or.inl ⟨Prod.ext (add_right_cancel hu) hr,rfl⟩

end Coupled
end Kitaev
