module

public import Chiral.PlaneWordZero
public import Chiral.PlaneCharged

/-!
# Local spin words are charged or equal a product of bonds with a fixed phase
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


theorem letters (h : Allowed l) :
    ∃ (z : ℂ) (s : List Link), Color l.length z ∧ ∀ t : View, t.op l = z • t.chain s := by
  rcases h with ⟨i,rfl⟩|⟨r,a,rfl⟩
  · exact ⟨Complex.I,[],by norm_num [Color,onsite],fun t => t.op_three i⟩
  exact ⟨1,[(r,a)],by norm_num [Color,edge],fun t => by rw [t.op_edge]; simp [View.chain]⟩

theorem serial {s : List (List Letter)} (h : ∀ u ∈ s, Allowed u) :
    ∃ (z : ℂ) (w : List Link), Color s.flatten.length z ∧
      ∀ t : View, t.op s.flatten = z • t.chain w := by
  induction s with
  | nil => exact ⟨1,[],by simp [Color],fun t => by simp [View.chain,View.op]⟩
  | cons u s ih =>
    obtain ⟨z,w,hz,hw⟩ := letters (h u (by simp))
    obtain ⟨x,v,hx,hv⟩ := ih fun a ha => h a (by simp [ha])
    rw [List.flatten_cons,List.length_append]
    refine ⟨z*x,w++v,hz.mul hx,fun t => ?_⟩
    rw [t.op_append,t.chain_append,hw,hv,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem reverse_chain (t : View) (s : List Link) : star (t.chain s) = t.chain s.reverse := by
  induction s with
  | nil => simp [View.chain]
  | cons e s ih =>
    change star (arm (t.site (e.1,false)) e.2*t.chain s) = _
    rw [List.reverse_cons,t.chain_append,star_mul,(arm_reflect _ _).herm.star_eq,ih]
    simp [View.chain]

theorem Color.drop {n m : ℕ} (h : Color (n+m) z) (hw : Color m w) :
    Color n (z*star w) := by
  rw [Color,star_mul,h,star_star,hw,pow_add]; ring

theorem to_links (h : code l ∈ moves) :
    ∃ (z : ℂ) (s : List Link), Color l.length z ∧ ∀ᶠ t in large, t.op l = z • t.chain s := by
  obtain ⟨v,hv,he⟩ := generate h
  have hh : code (l++v.flatten) = 0 := by rw [code_append,he,code_same]
  obtain ⟨z,hz,h₁⟩ := neutral hh
  obtain ⟨w,s,hw,h₂⟩ := serial hv
  rw [List.length_append] at hz
  refine ⟨z*star w,s.reverse,hz.drop hw,?_⟩
  filter_upwards [h₁] with t ht
  have hu : t.op v.flatten ∈ unitary (Obs t.side) :=
    word_unitary (f := t.atom) fun _ _ => σ_unitary _ _
  rw [t.op_append] at ht
  conv_lhs => rw [← mul_one (t.op l),← hu.2,← mul_assoc,ht,h₂]
  rw [star_smul,reverse_chain,Matrix.smul_mul,one_mul,smul_smul]

end PlaneSpin
end Kitaev
