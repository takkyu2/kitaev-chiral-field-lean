module

public import Chiral.Occupied

/-!
# Angular derivatives of the negative spectral projector at a regular value
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real

open scoped ContDiff

@[simp] theorem turnPhase_zero (z : ℂ) : turnPhase z 0 = z := by simp [turnPhase]

theorem phase_deriv (z : ℂ) : HasDerivAt (turnPhase z) (z * Complex.I) 0 := by
  have ht := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul z
  unfold turnPhase
  simpa using ht

theorem star_deriv {g : ℝ → ℂ} {u : ℂ} (hg : HasDerivAt g u 0) :
    HasDerivAt (fun t => star (g t)) (star u) 0 :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hg

theorem im_deriv {g : ℝ → ℂ} {u : ℂ} (hg : HasDerivAt g u 0) :
    HasDerivAt (fun t => (g t).im) u.im 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg

variable {x y κ : ℝ} {z w : ℂ}

theorem coord_deriv {a b : ℝ → ℂ} {u v : ℂ}
    (ha : HasDerivAt a u 0) (hb : HasDerivAt b v 0)
    (hd : 0 < delta x y κ (a 0) (b 0)) (hf : f x y (a 0) (b 0) = 0) :
    HasDerivAt (fun t => coord (occupied x y κ) (a t) (b t))
      (-(2:ℂ)⁻¹ * ((delta x y κ (a 0) (b 0) : ℂ)⁻¹ *
        star (Complex.I * (x*u+y*v)))) 0 := by
  have hg : HasDerivAt (fun t => f x y (a t) (b t)) (x*u+y*v) 0 :=
    ((ha.const_mul (x:ℂ)).const_add 1).add (hb.const_mul (y:ℂ))
  have hS := ((im_deriv ha).sub (im_deriv hb)).add (im_deriv (hb.fun_mul (star_deriv ha)))
  have hD := hg.norm_sq.add ((hS.const_mul (2*κ)).pow 2)
  have hn : deltaSq x y κ (a 0) (b 0) ≠ 0 := (Real.sqrt_pos.mp hd).ne'
  have hI := (hD.sqrt hn).ofReal_comp.fun_inv (Complex.ofReal_ne_zero.mpr hd.ne')
  have h := (hI.fun_mul (star_deriv (hg.const_mul Complex.I))).const_mul (-(2:ℂ)⁻¹)
  simp only [hf,mul_zero,star_zero,zero_add] at h
  simp only [coord,occupied_formula]
  exact h

def amp (d x : ℝ) := (2:ℝ)⁻¹ * (d⁻¹*x)

theorem tangents (hd : 0 < delta x y κ z w) (hf : f x y z w = 0) :
    tangent₁ (occupied x y κ) z w = (amp (delta x y κ z w) x : ℂ)*star z ∧
    tangent₂ (occupied x y κ) z w = (amp (delta x y κ z w) y : ℂ)*star w := by
  have ha := coord_deriv (phase_deriv z) (hasDerivAt_const (0:ℝ) w)
    (by simpa using hd : 0 < delta x y κ (turnPhase z 0) w) (by simpa using hf)
  have hb := coord_deriv (hasDerivAt_const (0:ℝ) z) (phase_deriv w)
    (by simpa using hd : 0 < delta x y κ z (turnPhase w 0)) (by simpa using hf)
  rw [tangent₁,tangent₂,ha.deriv,hb.deriv]
  simp [amp]
  constructor
  · linear_combination -(2:ℂ)⁻¹ * (delta x y κ z w : ℂ)⁻¹ * (x:ℂ) * conj z * Complex.I_sq
  linear_combination -(2:ℂ)⁻¹ * (delta x y κ z w : ℂ)⁻¹ * (y:ℂ) * conj w * Complex.I_sq

theorem jac_exact (hd : 0 < delta x y κ z w) (hf : f x y z w = 0) :
    jacobian (occupied x y κ) z w =
      -(amp (delta x y κ z w) x * amp (delta x y κ z w) y)*(w*star z).im := by
  rw [jacobian,(tangents hd hf).1,(tangents hd hf).2]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem occupied_smooth (hd : 0 < delta x y κ z w) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => occupied x y κ p.1 p.2 i j) (z,w) := by
  have hf : ContDiff ℝ ∞ (fun p : ℂ × ℂ => f x y p.1 p.2) := by unfold f; fun_prop
  have hst : ContDiff ℝ ∞ (fun z : ℂ => star z) := Complex.conjCLE.toContinuousLinearMap.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hof : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hs : ContDiff ℝ ∞ (fun p : ℂ × ℂ => S p.1 p.2) := by
    exact ((him.comp contDiff_fst).sub (him.comp contDiff_snd)).add
      (him.comp (contDiff_snd.mul (hst.comp contDiff_fst)))
  have hn : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ‖f x y p.1 p.2‖^2) := hf.norm_sq ℝ
  have hd' : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => delta x y κ p.1 p.2) (z,w) := by
    unfold delta
    apply ContDiffAt.sqrt
    · unfold deltaSq
      exact (hn.add ((contDiff_const.mul hs).pow 2)).contDiffAt
    exact (Real.sqrt_pos.mp hd).ne'
  have hi : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (↑(delta x y κ p.1 p.2) : ℂ)⁻¹) (z,w) := by
    apply ContDiffAt.inv
    · exact hof.contDiffAt.comp (z,w) hd'
    exact Complex.ofReal_ne_zero.mpr hd.ne'
  have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => symbol x y κ p.1 p.2 i j) := by
    fin_cases i <;> fin_cases j
    · exact hof.comp (contDiff_const.mul hs)
    · exact contDiff_const.mul hf
    · exact hst.comp (contDiff_const.mul hf)
    · exact (hof.comp (contDiff_const.mul hs)).neg
  exact contDiffAt_const.mul (contDiffAt_const.sub (hi.mul hm.contDiffAt))

end Bloch
end Kitaev
