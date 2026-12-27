module

public import Chiral.BerryOccupied

/-!
# Zero and one turn of the hopping function on the two vertical sides
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real Bloch
open scoped MatrixOrder

variable {x y κ : ℝ} (hx : Near x) (hy : Near y) (hk : κ ≠ 0)

theorem off_nonzero {t s : ℝ} (h : f x y (circlePoint t) (circlePoint s) ≠ 0) :
    (data hx hy hk).off t s ≠ 0 := by
  have hd := delta_pos hx hy hk (cp_norm t) (cp_norm s)
  rw [off_entry,occupied_formula]
  exact mul_ne_zero (by norm_num)
    (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne'))
      (star_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero h)))

theorem off_imaginary (t s : ℝ) :
    ((data hx hy hk).off t s * f x y (circlePoint t) (circlePoint s)).re = 0 := by
  rw [off_entry,occupied_formula]
  set d := delta x y κ (circlePoint t) (circlePoint s)
  set a := f x y (circlePoint t) (circlePoint s)
  have he : -((2:ℂ)⁻¹) * ((d:ℂ)⁻¹ * star (Complex.I * a)) * a =
      Complex.I * ↑((2:ℝ)⁻¹ * (d⁻¹ * Complex.normSq a)) := by
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_inv,
      Complex.ofReal_ofNat,← Complex.mul_conj]
    simp
    ring
  rw [he]
  simp

theorem on_zero (s : ℝ) :
    f x y (circlePoint 0) (circlePoint s) = (↑(1+x : ℝ) : ℂ) + y*circlePoint s := by
  simp [f]

theorem on_pi (s : ℝ) :
    f x y (circlePoint π) (circlePoint s) =
      circlePoint s * ((y:ℂ) + (↑(1-x : ℝ) : ℂ) * star (circlePoint s)) := by
  rw [f,cp_pi,mul_add,← mul_assoc,mul_comm (circlePoint s) (↑(1-x : ℝ) : ℂ),
    mul_assoc (↑(1-x : ℝ) : ℂ),FluxBound.scalar_phase _ (cp_norm s)]
  push_cast
  ring

include hx hy in
theorem positive_zero (s : ℝ) :
    0 < (f x y (circlePoint 0) (circlePoint s)).re := by
  rw [on_zero]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h : -(1:ℝ) ≤ (circlePoint s).re := by
    simpa only [cp_norm] using (abs_le.mp (Complex.abs_re_le_norm (circlePoint s))).1
  linarith only [hx.1,hy.2,mul_le_mul_of_nonneg_left h hy.pos.le]

include hx hy in
theorem positive_pi (s : ℝ) :
    0 < ((y:ℂ) + (↑(1-x : ℝ) : ℂ) * star (circlePoint s)).re := by
  have h : |(↑(1-x : ℝ) * star (circlePoint s) : ℂ).re| ≤ 1/5 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_star,cp_norm,mul_one,abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  rw [Complex.add_re,Complex.ofReal_re]
  linarith only [hy.1,(abs_le.mp h).1]

theorem edge_zero : (data hx hy hk).boundary 0 = 0 := by
  have hn (s : ℝ) : f x y (circlePoint 0) (circlePoint s) ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (.inl (positive_zero hx hy s)))
  have hd := cp_smooth.differentiable (by norm_num)
  have h := (data hx hy hk).boundary_value (t := 0) (ω := 0) (U := fun _ => 1)
    (G := fun s => f x y (circlePoint 0) (circlePoint s))
    (fun s => off_nonzero hx hy hk (hn s)) (fun _ => one_ne_zero) (positive_zero hx hy)
    (fun s => by simpa using hasDerivAt_const s (1:ℂ))
    (differentiable_const _ |>.add (differentiable_const _ |>.mul hd))
    (by rw [cp_pi,cp_neg_pi])
    (fun s => by rw [mul_one]; exact off_imaginary hx hy hk _ _)
  simpa using h

theorem edge_pi : (data hx hy hk).boundary π = -(2*π) := by
  let G := fun s : ℝ => (y:ℂ) + (↑(1-x : ℝ) : ℂ) * star (circlePoint s)
  have hn (s : ℝ) : f x y (circlePoint π) (circlePoint s) ≠ 0 := by
    rw [on_pi]
    exact mul_ne_zero (cp_nonzero _) (Complex.slitPlane_ne_zero
      (Complex.mem_slitPlane_iff.mpr (.inl (positive_pi hx hy s))))
  have hd : Differentiable ℝ (fun s => star (circlePoint s)) :=
    Complex.conjCLE.toContinuousLinearMap.differentiable.comp
      (cp_smooth.differentiable (by norm_num))
  have hG : Differentiable ℝ G :=
    (differentiable_const _).add ((differentiable_const _).mul hd)
  have h := (data hx hy hk).boundary_value (t := π) (ω := 1) (U := circlePoint) (G := G)
    (fun s => off_nonzero hx hy hk (hn s)) cp_nonzero (positive_pi hx hy)
    (fun s => by simpa using cp_deriv s)
    hG (by unfold G; rw [cp_pi,cp_neg_pi]) (fun s => by
      rw [mul_assoc]
      simpa only [on_pi,G] using off_imaginary hx hy hk π s)
  simpa using h

end Berry
end Kitaev
