module

public import Chiral.Bundle

/-!
# An odd polynomial approximating the sign on paired bands
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SignApprox
open Real

def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*n+1) * coeff n / (2*n+2)

def poly : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | n+1 => fun x => poly n x + coeff (n+1) * (1-x^2)^(n+1) * x

theorem coeff_bounds (n : ℕ) : 0 ≤ coeff n ∧ coeff n ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    have hp := ih.1
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [ih.2]

theorem poly_one (n : ℕ) : poly n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,ih]

theorem poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poly n) ((2*n+1) * coeff n * (1-x^2)^n) x := by
  induction n with
  | zero => simpa [poly,coeff] using hasDerivAt_id' x
  | succ n ih =>
    have hx := hasDerivAt_id' x
    have hs : HasDerivAt (fun y : ℝ => 1-y^2) (-(2*x)) x := by
      simpa using (hx.pow 2).const_sub 1
    have he := ih.add (((hs.pow (n+1)).const_mul (coeff (n+1))).mul hx)
    rw [poly]
    convert he using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,coeff]
    field_simp
    ring

def err (a : ℝ) (n : ℕ) := (2*n+1) * exp (-(a^2)*n)

theorem err_pos (a : ℝ) (n : ℕ) : 0 < err a n := by unfold err; positivity

theorem poly_error {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ 1) (n : ℕ) :
    |1-poly n x| ≤ err a n := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc x 1) :
      ‖(2*(n:ℝ)+1) * coeff n * (1-t^2)^n‖ ≤ err a n := by
    have he := hax.trans ht.1
    have hp := ha.trans he
    have hs : 0 ≤ 1-t^2 := by nlinarith [ht.2]
    have hh : 1-t^2 ≤ exp (-(a^2)) := by nlinarith [Real.add_one_le_exp (-(a^2))]
    obtain ⟨hc,hc'⟩ := coeff_bounds n
    rw [Real.norm_of_nonneg (by positivity),err,mul_comm (-(a^2)),Real.exp_nat_mul]
    exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ hs hh n) (by positivity) (by positivity)
  have hb := (convex_Icc x 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (poly_deriv n t).hasDerivWithinAt) hd (Set.left_mem_Icc.mpr hx)
    (Set.right_mem_Icc.mpr hx)
  rw [poly_one,Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr hx)] at hb
  exact hb.trans (mul_le_of_le_one_right (err_pos a n).le (by linarith))

end SignApprox
end Kitaev
