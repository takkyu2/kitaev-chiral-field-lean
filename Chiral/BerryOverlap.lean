module

public import Chiral.BerryCurl

/-!
# On the overlap, the difference of the two connections is a phase derivative
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real
open scoped MatrixOrder

namespace MapData
variable (q : MapData)

def off (t s : ℝ) : ℂ := ↑(q.c (t,s)) + ↑(q.d (t,s))*Complex.I
def offSlope (t s : ℝ) : ℂ := ↑(D e₂ q.c (t,s)) + ↑(D e₂ q.d (t,s))*Complex.I

theorem off_deriv (t s : ℝ) : HasDerivAt (q.off t) (q.offSlope t s) s :=
  (D₂ (q.diff_c (t,s))).ofReal_comp.add
    ((D₂ (q.diff_d (t,s))).ofReal_comp.mul_const Complex.I)

theorem off_sq (t s : ℝ) :
    Complex.normSq (q.off t s) = q.a (t,s)*(1-q.a (t,s)) := by
  rw [q.sphere]
  simp [Complex.normSq_apply,off,Complex.mul_re,Complex.mul_im]

theorem both {t s : ℝ} (h : q.off t s ≠ 0) :
    q.a (t,s) ≠ 0 ∧ q.flip.a (t,s) ≠ 0 := by
  have hn : q.a (t,s)*(1-q.a (t,s)) ≠ 0 := by
    rw [← q.off_sq,Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  exact ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

theorem overlap {t s : ℝ} (h : q.off t s ≠ 0) :
    q.A e₂ (t,s) - q.flip.A e₂ (t,s) = (q.offSlope t s / q.off t s).im := by
  obtain ⟨ha,hb⟩ := q.both h
  change 1 - q.a (t,s) ≠ 0 at hb
  rw [Complex.div_im,q.off_sq]
  simp only [A,Pi.div_apply,flip_W]
  change q.W e₂ (t,s) / q.a (t,s) - (-q.W e₂ (t,s))/(1-q.a (t,s)) = _
  simp [W_def,offSlope,off,Complex.mul_re,Complex.mul_im]
  field_simp
  ring

def boundary (t : ℝ) := edgeInt (q.A e₂) t - edgeInt (q.flip.A e₂) t

theorem boundary_integral {t : ℝ} (h : ∀ s : ℝ, q.off t s ≠ 0)
    {g : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (q.offSlope t s / q.off t s).im s) :
    q.boundary t = g π - g (-π) := by
  have ha := int_vert (g := q.A e₂) (t := t) fun s _ =>
    (q.A_smooth (q.both (h s)).1 e₂).continuousAt
  have hb := int_vert (g := q.flip.A e₂) (t := t) fun s _ =>
    (q.flip.A_smooth (q.both (h s)).2 e₂).continuousAt
  unfold boundary edgeInt
  rw [← intervalIntegral.integral_sub ha hb]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (ha.sub hb)
  intro s _
  rw [q.overlap (h s)]
  exact hg s

theorem area_compute (h₁ : ∀ p ∈ closedRect (-π) 0, q.a p ≠ 0)
    (h₂ : ∀ p ∈ closedRect 0 π, q.flip.a p ≠ 0) :
    areaInt q.F (-π) π = q.boundary 0 - q.boundary π := by
  have he : q.flip.F = q.F := funext q.flip_F
  have hp : edgeInt (q.A e₂) π = edgeInt (q.A e₂) (-π) := by
    unfold edgeInt
    exact intervalIntegral.integral_congr fun s _ => q.A₂_period s
  rw [area_split q.F_continuous,q.integral (neg_nonpos.mpr pi_pos.le) h₁]
  have hh := q.flip.integral pi_pos.le h₂
  rw [he] at hh
  rw [hh,boundary,boundary,hp]
  ring

end MapData

end Berry
end Kitaev
