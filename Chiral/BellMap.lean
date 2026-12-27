module

public import Chiral.BellTail
public import Chiral.BellBound

/-!
# Gaussian averages of modulated real-time evolutions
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

def ripple (a y t : ℝ) := (bell a t:ℂ) * osc y t

theorem ripple_norm (a y t : ℝ) : ‖ripple a y t‖ = bell a t := by
  rw [ripple,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (bell_pos _ _).le]

theorem ripple_cont (a y : ℝ) : Continuous (ripple a y) :=
  (Complex.continuous_ofReal.comp (bell_cont a)).mul (osc_cont y)

theorem ripple_product (a x y t : ℝ) : ripple a y t * osc x t =
    (bell a t:ℂ) * osc (y+x) t := by
  rw [ripple,mul_assoc,osc,osc,osc,← Complex.exp_add,mul_add,Complex.ofReal_add,add_mul]

theorem integrable_ripple (hh : H.IsHermitian) (ha : 0 < a) (A : Op d) (y : ℝ) :
    Integrable fun u => ripple a y u • evolve H u A := by
  apply ((bell_int ha).mul_const ‖A‖).mono'
    ((ripple_cont a y).smul (evolve_cont H A)).aestronglyMeasurable
  filter_upwards with u
  change ‖ripple a y u • evolve H u A‖ ≤ _
  rw [norm_smul,ripple_norm,evolve_norm hh]

def shifted (H : Op d) (F : Frame d) (b y : ℝ) (A : Op d) :=
  act H F (fun x => bell b (y+x)) A

theorem shifted_time (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (ha : 0 < a) (A : Op d) (y : ℝ) :
    mass a • shifted H F (dual a) y A = ∫ t, ripple a y t • evolve H t A := by
  apply by_blocks F
  intro i j
  rw [Matrix.mul_smul,Matrix.smul_mul,shifted,
    sandwich hh hf (block_r hh hf i) (block_l hf j),
    sandwich_integral _ _ (integrable_ripple hh ha A y)]
  simp only [Matrix.mul_smul,Matrix.smul_mul,evolve_block (block_r hh hf i) (block_l hf j),
    smul_smul,ripple_product,integral_smul_const,bell_transform ha,Complex.coe_smul]

theorem shifted_cont (H : Op d) (F : Frame d) (b : ℝ) (A : Op d) :
    Continuous (fun y => shifted H F b y A) := by
  unfold shifted act bell
  fun_prop

theorem smear_integral (hh : H.IsHermitian) (hf : Diagonalizes H F) (b M : ℝ) (A : Op d) :
    act H F (smear b M) A =
      (mass b)⁻¹ • ∫ y in Set.Ioc 0 M, shifted H F b y A := by
  apply by_blocks F
  intro i j
  have hi := (shifted_cont H F b A).integrableOn_Icc (μ := volume) (a := 0) (b := M)
  rw [Matrix.mul_smul,Matrix.smul_mul,sandwich hh hf (block_r hh hf i) (block_l hf j),
    sandwich_integral _ _ (hi.mono_set Set.Ioc_subset_Icc_self)]
  simp only [shifted,sandwich hh hf (block_r hh hf i) (block_l hf j),integral_smul_const,
    smul_smul,smear]

end Thermal
end Kitaev
