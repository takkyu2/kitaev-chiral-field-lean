module

public import Chiral.BerryOverlap

/-!
# Computing the transition integral by a single-valued logarithm
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real
open scoped MatrixOrder

theorem logarithmic {a b c x y z : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h₀ : (a*b*c).re = 0) (h₁ : ((x*b+a*y)*c+a*b*z).re = 0) :
    (x/a).im = -(y/b).im - (z/c).im := by
  have hi : (((x*b+a*y)*c+a*b*z)/(a*b*c)).im = 0 := by
    rw [Complex.div_im,h₀,h₁]
    simp
  have he : ((x*b+a*y)*c+a*b*z)/(a*b*c) = x/a + y/b + z/c := by
    field_simp
  rw [he,Complex.add_im,Complex.add_im] at hi
  linarith only [hi]

theorem log_im {g : ℝ → ℂ} {s : ℝ} {u : ℂ}
    (hg : HasDerivAt g u s) (h : 0 < (g s).re) :
    HasDerivAt (fun r => (Complex.log (g r)).im) (u/g s).im s := by
  have h₁ := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h))).scomp s hg
  rw [smul_eq_mul,← div_eq_mul_inv] at h₁
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h₁

namespace MapData
variable (q : MapData)

/-- The two factors U and G describe the known phase and the remainder in the
open right half-plane. A nonvanishing imaginary multiple does not change the
logarithmic derivative of the phase. -/
theorem boundary_value {t ω : ℝ} {U G : ℝ → ℂ}
    (h : ∀ s, q.off t s ≠ 0)
    (hu : ∀ s, U s ≠ 0) (hg : ∀ s, 0 < (G s).re)
    (du : ∀ s, HasDerivAt U (↑ω*Complex.I*U s) s)
    (dg : Differentiable ℝ G)
    (he : G π = G (-π))
    (hp : ∀ s, (q.off t s * U s * G s).re = 0) :
    q.boundary t = -ω * (2*π) := by
  let g := fun s : ℝ => -ω * s - (Complex.log (G s)).im
  have ht (s : ℝ) : HasDerivAt g (q.offSlope t s / q.off t s).im s := by
    have hz : G s ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (hg s)))
    have hG := (dg s).hasDerivAt
    have hr : HasDerivAt (fun s => (q.off t s * U s * G s).re)
        (((q.offSlope t s * U s + q.off t s * (↑ω*Complex.I*U s))*G s +
          q.off t s*U s*deriv G s).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        (((q.off_deriv t s).fun_mul (du s)).fun_mul hG)
    rw [funext hp] at hr
    have hi := logarithmic (h s) (hu s) hz (hp s) (hr.unique (hasDerivAt_const s 0))
    rw [mul_div_cancel_right₀ _ (hu s)] at hi
    rw [hi]
    simpa [g,Complex.mul_im,Pi.sub_def] using!
      (((hasDerivAt_id' s).const_mul (-ω)).sub (log_im hG (hg s)))
  rw [q.boundary_integral h ht]
  unfold g
  rw [he]
  ring

theorem area_opposite (h₁ : ∀ p ∈ closedRect (-π) 0, q.flip.a p ≠ 0)
    (h₂ : ∀ p ∈ closedRect 0 π, q.a p ≠ 0) :
    areaInt q.F (-π) π = q.boundary π - q.boundary 0 := by
  have he : q.flip.F = q.F := funext q.flip_F
  have hp : edgeInt (q.flip.A e₂) π = edgeInt (q.flip.A e₂) (-π) := by
    unfold edgeInt
    exact intervalIntegral.integral_congr fun s _ => q.flip.A₂_period s
  rw [area_split q.F_continuous,q.integral pi_pos.le h₂]
  have hh := q.flip.integral (neg_nonpos.mpr pi_pos.le) h₁
  rw [he] at hh
  rw [hh,boundary,boundary,hp]
  ring

end MapData

end Berry
end Kitaev
