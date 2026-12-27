module

public import Chiral.Isotropic

/-!
# The unique possible crossing on the anisotropic interpolation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real
variable {x y κ t : ℝ} {z w : ℂ}

theorem full_re (hz : ‖z‖ = 1) (he : 1 - z.re = 0) : z = 1 := by
  apply Complex.ext
  · simp; linarith
  have hh := unit_coords hz
  rw [show z.re = 1 by linarith] at hh
  simp
  nlinarith only [hh]

theorem zero_chiral (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hs : S z w = 0) :
    z = 1 ∨ w = 1 ∨ w = z := by
  have he := (S_chords hz hw).symm
  rw [hs,zero_pow (by decide : 2 ≠ 0)] at he
  simp only [mul_eq_zero,OfNat.ofNat_ne_zero,false_or] at he
  rcases he with (he|he)|he
  · exact Or.inl (full_re hz he)
  · exact Or.inr (Or.inl (full_re hw he))
  have hu := full_re (show ‖w*star z‖ = 1 by simp [hz,hw]) he
  right; right
  have hh := congrArg (· * z) hu
  rwa [mul_assoc,mul_comm (star z),FluxBound.scalar_phase _ hz,mul_one,one_mul] at hh

theorem away_one (hx : Near x) (hy : Near y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : ‖w‖ = 1) : f (t*x) (t*y) 1 w ≠ 0 := by
  intro he
  have hv := congrArg Complex.re he
  simp [f] at hv
  have hu := (abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw)).1
  have h := mul_le_mul_of_nonneg_left hu (mul_nonneg ht hy.pos.le)
  nlinarith only [hv,h,ht,ht',mul_le_mul_of_nonneg_left hx.1 ht,
    mul_le_mul_of_nonneg_left hy.2 ht]

theorem same_corner (hx : Near x) (hy : Near y) (ht : 0 < t)
    (hz : ‖z‖ = 1) (hf : f (t*x) (t*y) z z = 0) : z = -1 := by
  have hi := congrArg Complex.im hf
  have hr := congrArg Complex.re hf
  simp [f] at hi hr
  have htxy : 0 < t*x+t*y := add_pos (mul_pos ht hx.pos) (mul_pos ht hy.pos)
  have hb : z.im = 0 := (mul_eq_zero.mp (show (t*x+t*y)*z.im = 0 by linarith only [hi])).resolve_left
    htxy.ne'
  have he := unit_coords hz
  rw [hb] at he
  have hc : z.re = -1 := by
    rcases sq_eq_one_iff.mp (show z.re ^ 2 = 1 by linarith only [he]) with h|h
    · rw [h] at hr
      linarith only [hr,htxy]
    exact h
  exact Complex.ext (by simp [hc]) (by simp [hb])

theorem only_crossing (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hd : delta (t*x) (t*y) (t*κ) z w = 0) :
    z = -1 ∧ w = -1 ∧ t*(x+y) = 1 := by
  have hh := delta_sq (t*x) (t*y) (t*κ) z w
  rw [hd] at hh
  have hf : f (t*x) (t*y) z w = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hh,sq_nonneg (2*(t*κ)*S z w)]
  rcases ht.1.eq_or_lt with he|he
  · subst t; simp [f] at hf
  have hs : S z w = 0 := by
    have ha : 2 * (t*κ) * S z w = 0 := by
      nlinarith only [hh,sq_nonneg ‖f (t*x) (t*y) z w‖]
    exact (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero he.ne' hk))
  rcases zero_chiral hz hw hs with rfl|rfl|rfl
  · exact False.elim (away_one hx hy ht.1 ht.2 hw hf)
  · rw [← f_flip] at hf
    exact False.elim (away_one hy hx ht.1 ht.2 hz hf)
  have hv := same_corner hx hy he hz hf
  refine ⟨hv,hv,?_⟩
  have h := congrArg Complex.re hf
  simp [f,hv] at h
  linarith

theorem corner_symbol (x y κ : ℝ) :
    symbol x y κ (-1) (-1) = (1-x-y) • bondSymbol 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol,bondSymbol,S,f,Complex.real_smul] <;> ring

theorem corner_delta (hx : Near x) (hy : Near y) (κ : ℝ) :
    delta x y κ (-1) (-1) = x+y-1 := by
  have he : f x y (-1) (-1) = -((x+y-1 : ℝ):ℂ) := by simp [f]; ring
  have hh : 0 < x+y-1 := by linarith [hx.1,hy.1]
  rw [delta,deltaSq,he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  simp [S,Real.sqrt_sq hh.le]

end Bloch
end Kitaev
