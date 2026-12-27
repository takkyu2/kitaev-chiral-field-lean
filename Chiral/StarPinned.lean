module

public import Chiral.LocalSeed
public import Chiral.StarLocal

/-!
# The two possible star centres at a fixed first field edge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

variable {c : Axis}

def starOrder (x y w : ℝ) (a b c : Axis) (i : Site L) :=
  tricom x y w (Coupled.ends i a) (Coupled.ends i b) (Coupled.ends i c)

def starSlice (x y w : ℝ) (i : Site L) (a : Axis) :=
  -(∑ b, ∑ c, if distinct a b c then starOrder x y w a b c i else 0)

def starAtEdge (x y w : ℝ) (p : Cell L) :=
  responseStar x y w (p,false) + ∑ a, starSlice x y w (p+offset L a,true) a

theorem starSlice_sum (i : Site L) : (∑ a, starSlice x y w i a) = responseStar x y w i := by
  rw [responseStar,six,← Finset.sum_neg_distrib]
  rfl

theorem star_support (hL : 2 < L) (hd : distinct a b c) {o : Cell L}
    (ht : flat L * tricom x y w (edgeField a p) (edgeField b q) (edgeField c o) * flat L ≠ 0) :
    ∃ i : Site L, foot i a = p ∧ foot i b = q ∧ foot i c = o := by
  apply Coupled.center hL hd
  intro μ
  by_contra hn
  have he : edgeGrade μ a p + edgeGrade μ b q + edgeGrade μ c o = 1 :=
    (by decide : ∀ z : Bit, z ≠ 0 → z = 1) _ hn
  exact ht (vanish_three (edge_cross _ _ _) (edge_cross _ _ _) (edge_cross _ _ _) he _ _ _)

theorem pin_star (hL : 2 < L) (hd : distinct a b c) (p : Cell L) :
    flat L * tricom x y w (edgeField a p) (component L b) (component L c) * flat L =
      flat L * (starOrder x y w a b c (p,false) +
        starOrder x y w a b c (p+offset L a,true)) * flat L := by
  let i := fun u : Bool => if u then (p+offset L a,true) else (p,false)
  let f := fun u => (foot (i u) b,foot (i u) c)
  let G : Cell L × Cell L → Obs L := fun z =>
    flat L * tricom x y w (edgeField a p) (edgeField b z.1) (edgeField c z.2) * flat L
  have hi (u : Bool) : foot (i u) a = p := by cases u <;> simp [foot,i]
  have hf : Function.Injective f := by
    intro u v he
    have hh := foot_unique hL.le (of_decide_eq_true hd).1
      ((hi u).trans (hi v).symm) (Prod.mk.inj he).1
    have hu (s : Bool) : (i s).2 = s := by cases s <;> rfl
    exact (hu u).symm.trans ((congrArg Prod.snd hh).trans (hu v))
  have ht : (∑ u, flat L * starOrder x y w a b c (i u) * flat L) = ∑ z, G z := by
    apply Fintype.sum_of_injective f hf
    · rintro ⟨q,o⟩ hn
      by_contra hh
      obtain ⟨⟨t,u⟩,hr,hq,ho⟩ := star_support hL hd hh
      have hu : i u = (t,u) := by
        cases u <;> simp [foot,i] at hr ⊢
        · exact hr.symm
        exact (sub_eq_iff_eq_add.mp hr).symm
      apply hn
      exact ⟨u,by simp only [f,hu,hq,ho]⟩
    intro u
    have he : edgeField a p = Coupled.ends (i u) a := (hi u) ▸ edge_center (i u) a
    simp only [G,f,edge_center,he,starOrder]
  rw [Fintype.sum_bool,add_comm, Fintype.sum_prod_type] at ht
  rw [edge_sum b,edge_sum c,tricom_sum2]
  simp only [tricom_sum3,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul]
  exact ht.symm

end PlaneSpin
end Kitaev
