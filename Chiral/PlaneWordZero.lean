module

public import Chiral.PlaneEmbed
public import Chiral.PlaneBondList

/-!
# A phase uniform in the marked cell and the orientation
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


def crosses (x y : Letter) : Bit := if x.1 = y.1 ∧ x.2 ≠ y.2 then 1 else 0

theorem cross_plane (x y : Letter) :
    ∀ᶠ t in large, Cross (t.atom x) (t.atom y) (crosses x y) := by
  filter_upwards [site_exact x.1 y.1] with t ht
  by_cases h : x.1 = y.1
  · by_cases he : x.2 = y.2
    · have hx := Prod.ext h he
      subst y
      simp [crosses,Commute.refl]
    rw [crosses,ite_eq_left ⟨h,he⟩,cross_one,View.atom,View.atom,h]
    exact σ_anticommute _ he
  rw [crosses,ite_eq_right (by simp [h]),cross_zero]
  exact σ_commute (mt ht h) _ _

theorem commute_past (x : Letter) (u : List Letter) :
    ∀ᶠ t in large, Cross (t.atom x) (t.op u) (u.map (crosses x)).sum := by
  induction u with
  | nil => exact Eventually.of_forall fun _ => by simp [View.op]
  | cons y u ih =>
    filter_upwards [ih,cross_plane x y] with t ht hh
    exact hh.mul_right ht

def Color (n : ℕ) (z : ℂ) := star z = (-1:ℂ)^n*z

theorem Color.mul {n m : ℕ} (hz : Color n z) (hw : Color m w) : Color (n+m) (z*w) := by
  rw [Color,star_mul,hz,hw,pow_add]; ring

theorem Color.conj {n : ℕ} (hz : Color n z) : Color n (star z) := by
  unfold Color at *
  simpa [mul_comm] using congrArg star hz

theorem neutral (h : code l = 0) :
    ∃ z : ℂ, Color l.length z ∧ ∀ᶠ t in large, t.op l = z • (1:Obs t.side) := by
  induction l using (measure (fun l : List Letter => l.length)).wf.induction with
  | h l ih =>
    cases l with
    | nil => exact ⟨1,by simp [Color],Eventually.of_forall fun t => by simp [View.op]⟩
    | cons x u =>
      obtain ⟨s,v,rfl⟩ := match_head h
      have hh : code (s++v) = 0 := by
        rw [code_cons,code_append,code_cons] at h
        rw [show bit x + (code s + (bit x+code v)) = bit x+bit x+(code s+code v) by abel,
          show bit x+bit x = 0 by simpa [code_cons,code_nil] using code_same [x],zero_add] at h
        rwa [code_append]
      obtain ⟨z,hz,ht⟩ := ih (s++v) (by change (s++v).length < (x::(s++x::v)).length; simp) hh
      let e := (s.map (crosses x)).sum
      refine ⟨sign₂ e*z,?_,?_⟩
      · have hs : star (sign₂ e) = sign₂ e := by unfold sign₂; split <;> simp
        rw [Color,star_mul,hs,hz]
        simp only [List.length_cons,List.length_append]
        rw [show s.length+(v.length+1)+1 = s.length+v.length+2 by omega,pow_add]
        ring
      filter_upwards [ht,commute_past x s] with t hc hd
      change t.atom x*t.op (s++x::v) = _
      rw [View.op_append,← mul_assoc,hd,Matrix.smul_mul]
      change sign₂ e • (t.op s * t.atom x * (t.atom x * t.op v)) = _
      rw [mul_assoc,← mul_assoc (t.atom x),View.atom,σ_sq,one_mul,← View.op_append,hc,smul_smul]

end PlaneSpin
end Kitaev
