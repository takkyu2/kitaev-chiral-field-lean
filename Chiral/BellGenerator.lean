module

public import Chiral.BellMap

/-!
# Gaussian approximate continuation generator and the commutator identity
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}
variable {K U V Q : Op d} {D : Frame d}

def slope (b x : ℝ) := (bell b x - 1)/x
def drift (H : Op d) (F : Frame d) (b : ℝ) (V : Op d) :=
  act H F (slope b) V

theorem slope_neg (b x : ℝ) : slope b (-x) = -(slope b x) := by
  rw [slope,slope,bell,bell,neg_sq,div_neg]

theorem drift_skew (H : Op d) (F : Frame d) (b : ℝ) (hv : V.IsHermitian) :
    star (drift H F b V) = -drift H F b V := by
  rw [drift,reverse_act _ _ _ hv]
  simp only [slope_neg,act,neg_smul,Finset.sum_neg_distrib]

theorem slope_cancel (b x : ℝ) : 1 + x * slope b x = bell b x := by
  by_cases hx : x = 0
  · simp [hx,bell]
  rw [slope,mul_div_cancel₀ _ hx,add_sub_cancel]

theorem drift_linear (hh : H.IsHermitian) (hf : Diagonalizes H F) (b : ℝ) (V : Op d) :
    V + bracket H (drift H F b V) = act H F (bell b) V := by
  apply by_blocks F
  intro i j
  have hx := block_r hh hf i
  have hy := block_l hf j
  rw [mul_add,add_mul,bracket_at hx hy,drift,sandwich hh hf hx hy,
    sandwich hh hf hx hy,smul_smul,← slope_cancel b _,add_smul,one_smul]

theorem ripple_int (ha : 0 < a) (x : ℝ) :
    Integrable (fun u => (bell a u:ℂ) * osc x u) := by
  apply (bell_int ha).mono' (ripple_cont a x).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => (ripple_norm a x t).le

theorem prim_integral (ha : 0 < a) (x : ℝ) :
    (∫ u, (bell a u:ℂ) * primitive x u) = ↑(mass a * slope (dual a) x) := by
  by_cases hx : x = 0
  · subst x
    have ht := integral_neg_eq_self (fun t : ℝ => (bell a t:ℂ) * primitive 0 t) volume
    have he (t : ℝ) : (bell a (-t):ℂ) * primitive 0 (-t) =
        -((bell a t:ℂ) * primitive 0 t) := by
      rw [prim_zero,prim_zero,Complex.ofReal_neg,mul_neg,mul_neg,bell,bell,neg_sq]
    simp only [he,integral_neg] at ht
    rw [neg_eq_self.mp ht]
    simp [slope]
  apply mul_right_cancel₀ (show (x:ℂ) ≠ 0 by exact_mod_cast hx)
  rw [← integral_mul_const]
  simp_rw [mul_assoc,prim_eq,mul_sub,mul_one]
  have hi : Integrable (fun t => (bell a t:ℂ)) := (bell_int ha).ofReal
  rw [integral_sub (ripple_int ha x) hi,bell_transform ha,
    integral_complex_ofReal,bell_integral,← Complex.ofReal_mul,← Complex.ofReal_sub]
  congr 1
  rw [slope,mul_assoc,div_mul_cancel₀ _ hx]
  ring

end Thermal
end Kitaev
