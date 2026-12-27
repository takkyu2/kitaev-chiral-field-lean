module

public import Chiral.ModeMask
public import Chiral.SliceColumns

/-!
# Finite functional calculus and comparison of different eigenbases
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A B D V : Op n}
variable {f g : ℝ → ℝ} {a t : ℝ}

namespace Chart

theorem plus_eval (c : Chart A) (f g : ℝ → ℝ) :
    c.eval f + c.eval g = c.eval (fun x => f x + g x) := by
  rw [eval,eval,← dress_add,← rd_add]; rfl

theorem eval_id (c : Chart A) : c.eval (fun x => x) = A := c.eq.symm

theorem eval_one (c : Chart A) : c.eval (fun _ => 1) = 1 := by rw [c.eval_const,one_smul]

theorem eval_zero (c : Chart A) : c.eval (fun _ => 0) = 0 := by rw [c.eval_const,zero_smul]

theorem eval_eq (c : Chart A) (h : ∀ i, f (c.v i) = g (c.v i)) : c.eval f = c.eval g :=
  congrArg (dress c.U) (congrArg rd (funext h))

theorem eval_abs (c : Chart A) (i : n) : |c.v i| ≤ ‖A‖ := by
  have he := SignApprox.entry_le (rd c.v) i i
  rw [← norm_dress c.ok (rd c.v),← c.eq] at he
  simpa [rd] using he

theorem norm_eval [Nonempty n] (c : Chart A) (ha : 0 ≤ a) (h : ∀ i, |f (c.v i)| ≤ a) :
    ‖c.eval f‖ ≤ a := by
  rw [square_bound ha,star_eval,mul_eval,eval,← dress_one c.ok,← dress_smul,← rd_const]
  apply dress_mono
  apply rd_mono
  intro i
  rw [← sq]
  exact sq_le_sq.mpr ((h i).trans (le_abs_self _))

theorem eval_le_one [Nonempty n] (c : Chart A) (h : ∀ x, |f x| ≤ 1) : ‖c.eval f‖ ≤ 1 :=
  c.norm_eval zero_le_one fun _ => h _

theorem diag_intertwine {u v : n → ℝ} (h : rd u * D = D * rd v) (f : ℝ → ℝ) :
    rd (fun i => f (u i)) * D = D * rd (fun i => f (v i)) := by
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [rd,diagonal_mul,mul_diagonal] at he ⊢
  by_cases hh : D i j = 0
  · simp [hh]
  have hu : u i = v j := Complex.ofReal_injective
    (mul_right_cancel₀ hh (he.trans (mul_comm _ _)))
  rw [hu,mul_comm]

theorem intertwine (c : Chart A) (d : Chart B) (h : A*D = D*B) (f : ℝ → ℝ) :
    c.eval f * D = D * d.eval f := by
  rw [c.eq,d.eq,dress,dress] at h
  have hv := congrArg (fun X => star c.U * X * d.U) h
  simp only [← mul_assoc,c.ok.1,one_mul] at hv
  rw [mul_assoc _ (star d.U) d.U,d.ok.1,mul_one] at hv
  have ht := diag_intertwine (D := star c.U * D * d.U) (u := c.v) (v := d.v)
    (by simpa only [mul_assoc] using hv) f
  have he := congrArg (fun X => c.U * X * star d.U) ht
  simp only [← mul_assoc,c.ok.2,one_mul] at he
  rw [mul_assoc _ d.U (star d.U),d.ok.2,mul_one] at he
  simpa only [eval,dress,mul_assoc] using he

theorem invariant (c d : Chart A) (f : ℝ → ℝ) : c.eval f = d.eval f := by
  simpa using c.intertwine d (D := 1) (by simp) f

def turn (c : Chart A) (h : V ∈ unitary (Op n)) : Chart (dress V A) :=
  ⟨V*c.U,(unitary _).mul_mem h c.ok,c.v,by rw [dress_chain,← c.eq]⟩

theorem turn_eval (c : Chart A) (h : V ∈ unitary (Op n)) (f : ℝ → ℝ) :
    (c.turn h).eval f = dress V (c.eval f) := dress_chain _ _ _

end Chart

end Shell
end Kitaev
