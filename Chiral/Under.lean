module

public import Chiral.SpinCut

/-!
# Spectral restriction with a closed upper endpoint
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

variable {u t : ℝ}

def under (c : Chart Z) (t : ℝ) := 1 - beyond c t

theorem under_proj (c : Chart Z) (t : ℝ) : IsStarProjection (under c t) :=
  (beyond_proj c t).one_sub

theorem under_comm (c : Chart Z) (t : ℝ) (h : Commute Z X) : Commute (under c t) X :=
  (Commute.one_left _).sub_left (c.intertwine c h.eq _)

theorem under_kill (c : Chart Z) (h : Kills Z t X) : X * under c t = 0 := by
  rw [under,mul_sub,mul_one,beyond_eq h,sub_self]

theorem flat_chart (u : ℝ) : (u • (1:Op d)) = dress 1 (rd (fun _ => u)) := by
  rw [rd_const]; simp [dress]

def constant_chart (d : Type) [Fintype d] [DecidableEq d] (u : ℝ) : Chart (u • (1:Op d)) :=
  ⟨1,(unitary _).one_mem,fun _ => u,flat_chart u⟩

theorem under_action (c : Chart Z) (t : ℝ) (h : Z * X = u • X) :
    under c t * X = if u ≤ t then X else 0 := by
  have hh := c.intertwine (constant_chart d u)
    (D := X) (h.trans (by rw [Matrix.mul_smul,mul_one])) (above t)
  rw [under,sub_mul,one_mul,beyond,hh]
  have hc : (constant_chart d u).eval (above t) = above t u • (1:Op d) :=
    (constant_chart d u).eval_const (above t u)
  rw [hc,Matrix.mul_smul,mul_one]
  by_cases ht : u ≤ t
  · simp [above,not_lt.mpr ht,ht]
  simp [above,lt_of_not_ge ht,ht]

theorem under_vector (c : Chart Z) (t : ℝ) {v : d → ℂ} (h : Z *ᵥ v = u • v) :
    under c t *ᵥ v = if u ≤ t then v else 0 := by
  let X : Op d := of fun i _ => v i
  have he : Z * X = u • X := by
    ext i j
    exact congrFun h i
  have hh := under_action c t he
  funext i
  split
  next ht =>
    rw [ite_eq_left ht] at hh
    exact congrFun (congrFun hh i) i
  next ht =>
    rw [ite_eq_right ht] at hh
    exact congrFun (congrFun hh i) i

theorem kills_of_under (c : Chart Z) (h : X * under c t = 0) : Kills Z t X := by
  intro v u hu hv
  have he := under_vector c t hv
  rw [ite_eq_left hu] at he
  rw [← he,mulVec_mulVec,h,zero_mulVec]

theorem under_bound (c : Chart Z) (t : ℝ) : Z * under c t ≤ t • under c t := by
  have he : under c t = c.eval (fun z => 1-above t z) := by
    rw [under,beyond,← c.eval_one,c.sub_eval]
  rw [he]
  conv_lhs => lhs; rw [← c.eval_id]
  rw [c.mul_eval,c.scale_eval]
  apply c.eval_mono
  intro z
  unfold above
  split <;> simp; linarith

end Soft
end Kitaev
