module

public import Chiral.PeriodicMode

/-!
# Approximating the continuous dispersion on a general twisted grid
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Grid
open Real FluxBound

variable {L : ℕ} [NeZero L]

theorem exp_angle (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x-y| := by
  have hh : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      (Complex.exp (Complex.I * (↑(x-y) : ℂ)) - 1) * Complex.exp (y * Complex.I) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [hh,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem root_approx {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ i : ZMod L, ‖root i-z‖ ≤ 2*π/L := by
  have hl := NeZero.pos L
  let s : ℝ := 2*π/L
  have hs : 0 < s := by unfold s; positivity
  let j := ⌊z.arg / s⌋
  have hh : |s*j-z.arg| ≤ s := by
    have ha : j * s ≤ z.arg := (le_div_iff₀ hs).mp (Int.floor_le _)
    have hb : z.arg < (j+1:ℝ) * s := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
    rw [abs_le]
    constructor <;> linarith
  have he : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have hr : root (j : ZMod L) = Complex.exp (↑(s*j : ℝ) * Complex.I) := by
    rw [root,ZMod.stdAddChar_coe]
    unfold s
    push_cast
    congr 1
    ring
  refine ⟨j,?_⟩
  have ht := (exp_angle (s*j) z.arg).trans hh
  rwa [← hr,he] at ht

theorem grid_approx {z t : ℂ} (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) :
    ∃ i : ZMod L, ‖t*root i - z‖ ≤ 2*π/L := by
  obtain ⟨i,hi⟩ := root_approx (L := L) (z := star t * z) (by simp [hz,ht])
  have he := congrArg (fun u => u * z) (scalar_phase t ht)
  rw [mul_assoc,one_mul] at he
  refine ⟨i,?_⟩
  calc
    _ = ‖t * (root i - star t * z)‖ := by rw [mul_sub,he]
    _ ≤ _ := by rw [norm_mul,ht,one_mul]; exact hi

end Grid

namespace Bloch
open Real

variable {x y κ : ℝ} {z w a b : ℂ}

theorem f_lipschitz (hx : Near x) (hy : Near y) (z w a b : ℂ) :
    ‖f x y z w - f x y a b‖ ≤ 2 * (‖z-a‖ + ‖w-b‖) := by
  have he : f x y z w - f x y a b = x * (z-a) + y * (w-b) := by unfold f; ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hx.pos,abs_of_pos hy.pos,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [hy.2]) (norm_nonneg _))

theorem S_lipschitz (hz : ‖z‖ = 1) (hb : ‖b‖ = 1) (w a : ℂ) :
    |S z w - S a b| ≤ 2 * (‖z-a‖ + ‖w-b‖) := by
  have he : w * star z - b * star a = (w-b)*star z + b*star (z-a) := by
    rw [star_sub]
    ring
  have h := Complex.abs_im_le_norm (w * star z - b * star a)
  rw [he] at h
  have h₁ := h.trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,norm_star,norm_star,hz,hb,one_mul,mul_one,← he,Complex.sub_im] at h₁
  have h₂ := Complex.abs_im_le_norm (z-a)
  have h₃ := Complex.abs_im_le_norm (w-b)
  rw [Complex.sub_im] at h₂ h₃
  rw [S,S,abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

def radiusPair (x y κ : ℝ) (z w : ℂ) : ℂ := ⟨‖f x y z w‖,2*κ*S z w⟩

theorem delta_norm (x y κ : ℝ) (z w : ℂ) : delta x y κ z w = ‖radiusPair x y κ z w‖ := by
  rw [delta,Complex.norm_def,Complex.normSq_apply,radiusPair,deltaSq]
  simp [sq]

theorem delta_lipschitz (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hz : ‖z‖ = 1) (hb : ‖b‖ = 1) (w a : ℂ) :
    |delta x y κ z w - delta x y κ a b| ≤ 6 * (‖z-a‖ + ‖w-b‖) := by
  rw [delta_norm,delta_norm]
  apply (abs_norm_sub_norm_le _ _).trans
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [radiusPair,Complex.sub_re,Complex.sub_im]
  have he := (abs_norm_sub_norm_le _ _).trans (f_lipschitz hx hy z w a b)
  rw [← mul_sub,abs_mul (2*κ),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := mul_le_mul hk (S_lipschitz hz hb w a) (abs_nonneg _) zero_le_one
  linarith

end Bloch
end Kitaev
