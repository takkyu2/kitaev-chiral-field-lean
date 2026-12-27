module

public import Chiral.EchoTree

/-!
# A single spin sees three adjacent bonds in the time derivative
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


open Coupled

def adjacent (i : Strip) (a : Axis) : Strip :=
  if i.2 then (i.1-shift a,false) else (i.1+shift a,true)

theorem View.adjacent_eq (t : View) (i : Strip) (a : Axis) :
    t.site (adjacent i a) = nbr (t.site i) a := by
  rcases i with ⟨p,b⟩
  cases b
  · exact t.neighbor p a
  have hh := t.neighbor (p-shift a) a
  rw [sub_add_cancel] at hh
  rw [hh,Wick.neighbor_neighbor]
  rfl

theorem tree_arm (i : Strip) (a : Axis) :
    let V : Family := fun t => arm (t.site i) a
    Tree 2 1 V V := by
  let l : List Letter := [(i,a),(adjacent i a,a)]
  have hh := Tree.word_of l
  rw [mirror,show l.length = 2 from rfl,neg_one_sq,one_smul] at hh
  have hs : word l = fun t => arm (t.site i) a := by
    funext t
    simp only [word,View.op,View.atom,l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,t.adjacent_eq,arm]
  rw [hs] at hh
  exact hh

theorem tree_defect (hx : Near x) (hy : Near y) (j : Letter) :
    let V : Family := fun t => defect (exchange x y) (t.site j.1) j.2
    Tree 2 12 V V := by
  let A (b : Axis) : Family :=
    fun t => if b = j.2 then 0 else (2*exchange x y b) • arm (t.site j.1) b
  have hh (b : Axis) : Tree 2 4 (A b) (A b) := by
    by_cases hb : b = j.2
    · have he : A b = 0 := by funext t; simp [A,hb]
      rw [he]; exact Tree.zero _ (by norm_num)
    have h₀ : |2*exchange x y b| ≤ 4 := by
      rw [abs_le]
      fin_cases b <;> norm_num [exchange] <;>
        constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    have he : A b = ((2*exchange x y b : ℝ) : ℂ) • (fun t : View => arm (t.site j.1) b) := by
      funext t
      simp only [A,ite_eq_right hb,Pi.smul_apply,Complex.coe_smul]
    rw [he]
    have ht := ((tree_arm j.1 b).scale ((2*exchange x y b : ℝ) : ℂ)).weaken le_rfl
      (show ‖((2*exchange x y b : ℝ) : ℂ)‖*1 ≤ 4 by rw [mul_one,Complex.norm_real,Real.norm_eq_abs]; exact h₀)
    rw [Complex.star_def,Complex.conj_ofReal] at ht
    exact ht
  have he : (∑ b, A b) = (fun t : View => defect (exchange x y) (t.site j.1) j.2) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  have hk := Tree.sum_three hh
  rw [he,show (3:ℝ)*4 = 12 by norm_num] at hk
  exact hk

def staticAt (x y : ℝ) : Family := fun t => exactH t.side x y 0
def impulse (x y u : ℝ) : Family := fun t => u • ((-Complex.I) • staticAt x y t)
def jump (x y u : ℝ) (A : Family) : Family := fun t => bracket (A t) (impulse x y u t)

theorem jump_letter (x y u : ℝ) (j : Letter) :
    jump x y u (word [j]) = ((u:ℂ)*(-Complex.I)) •
      ((fun t : View => defect (exchange x y) (t.site j.1) j.2) * word [j]) := by
  funext t
  have ht := pull_static (t.site j.1) j.2 (exchange x y) 0
  simp only [zero_smul,sub_zero] at ht
  have hu := pull_left (staticAt x y t) (t.site j.1) j.2
  change pull (staticAt x y t) _ _ = staticAt x y t + _ at ht
  rw [ht,add_mul] at hu
  simp only [jump,bracket,impulse,← Complex.coe_smul,smul_smul,word,View.op,View.atom,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Pi.smul_apply,Pi.mul_apply,
    Matrix.mul_smul,Matrix.smul_mul,hu,smul_add,add_sub_cancel_left]

end PlaneSpin
end Kitaev
