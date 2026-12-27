module

public import Chiral.RowFilter
public import Chiral.BellLight

/-!
# Separating frequencies across a three-state band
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

def price (H : Op d) (F : Frame d) (b g u : ℝ) (A : Op d) :=
  3 * (‖band F*A*band F‖ + ‖A‖ * tail b g + ‖bracket H A‖ * u⁻¹)

theorem adjoint_act (H : Op d) (F : Frame d) (f : ℝ → ℝ) (A : Op d) :
    star (act H F f A) = act H F (fun x => f (-x)) (star A) := by
  have hp (i) : star (pure (F i)) = pure (F i) := pure_hermitian _
  simp only [act,star_sum,star_smul,star_mul,hp,star_trivial,neg_sub,mul_assoc]
  rw [Finset.sum_comm]

theorem price_star (hh : H.IsHermitian) (F : Frame d) (b g u : ℝ) (A : Op d) :
    price H F b g u (star A) = price H F b g u A := by
  have hc : bracket H (star A) = -star (bracket H A) := by
    rw [bracket,bracket,star_sub,star_mul,star_mul,show star H = H from hh,neg_sub]
  have hp : band F * star A * band F = star (band F * A * band F) := by
    rw [star_mul,star_mul,show star (band F) = band F from band_hermitian _,mul_assoc]
  rw [price,price,hc,hp,norm_neg,norm_star,norm_star,norm_star]

theorem act_sub_one (H : Op d) (F : Frame d) (f : ℝ → ℝ) (A : Op d) :
    act H F f A - A = act H F (fun x => f x - 1) A := by
  simp only [act,sub_smul,one_smul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,mul_one,sum_pure,← Finset.sum_mul,one_mul]

theorem low_left (hd : 4 ≤ Fintype.card d) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hg : 0 < g) (hgap : g ≤ E H 4 - E H 3) (hb : 0 < b) (hu : 0 < u) (A : Op d) :
    ‖band F * (act H F (smear b (u+g)) A - A)‖ ≤ price H F b g u A := by
  rw [act_sub_one]
  apply bottom_rows (by omega)
  intro i hi
  apply row_bound hh hf hi hu (tail_pos b g).le
  · intro x
    have hm := smear_mem hb (u+g) x
    exact abs_le.mpr ⟨by linarith [hm.1],by linarith [hm.2]⟩
  intro j hj h
  have he := apart hh hgap hi hj
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (smear_mem hb _ _).2)]
  exact window_large hb hg.le (by linarith) (by linarith)

theorem low_right (hd : 4 ≤ Fintype.card d) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hg : 0 < g) (hgap : g ≤ E H 4 - E H 3) (hb : 0 < b) (hu : 0 < u) (A : Op d) :
    ‖act H F (smear b (u+g)) A * band F‖ ≤ price H F b g u A := by
  rw [← norm_star,star_mul,adjoint_act,show star (band F) = band F from band_hermitian _,
    ← price_star hh]
  apply bottom_rows (by omega)
  intro i hi
  apply row_bound hh hf hi hu (tail_pos b g).le
  · intro x
    have hm := smear_mem hb (u+g) (-x)
    exact (abs_of_nonneg hm.1).le.trans hm.2
  intro j hj _
  rw [neg_sub,abs_of_nonneg (smear_mem hb _ _).1]
  exact window_small hb hg.le (apart hh hgap hi hj) _

end Thermal
end Kitaev
