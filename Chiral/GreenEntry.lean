module

public import Chiral.RebaseGrid
public import Chiral.InvBlock

/-!
# The 2 by 2 Green matrix at a genuine bond of the torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid FluxBound
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]

open Coeff

theorem fft_apply (f : Cell L → ℂ) (i r : Cell L) :
    fft f i (i+r) = (∑ k : Cell L, (f k * star (wave r k))) / (L:ℂ)^2 := by
  rw [fft,dress,Matrix.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have he : wave i k * star (wave i k) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm]
    norm_num
  rw [mul_diagonal,Matrix.star_apply,Grid.basis,of_apply,of_apply,wave_add,star_div₀,
    star_natCast,star_mul]
  linear_combination (f k * star (wave r k)/(L:ℂ)^2) * he

def scalarG (L : ℕ) [NeZero L] (x : ℝ) := meanCell (fun i : Cell L => (x + bandSq i)⁻¹)

theorem scalar_identity (L : ℕ) [NeZero L] {x : ℝ} (hx : 0 < x) :
    x * scalarG L x = localU L x := by
  rw [localU_eq L hx,scalarG,← mean_scale]
  simp only [div_eq_mul_inv]

theorem diagonal_G (x : ℝ) (i : Cell L) : green L x i i = (scalarG L x : ℂ) := by
  have he := fft_apply (weight x) i 0
  simpa [wave,green,scalarG,meanCell,weight] using he

theorem hop_G (x : ℝ) (i : Cell L) (a : Axis) :
    (hop L * green L x) i (i+offset L a) = ((avgV L x/3:ℝ):ℂ) := by
  have he : ∑ k : Cell L, amplitude k * weight x k * star (wave (offset L a) k) =
      ∑ k : Cell L, amplitude k * weight x k := by
    calc
      _ = ∑ k : Cell L, amplitude (rebase a k) * weight x (rebase a k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [amp_rebase,weight,weight,band_rebase]
        ring
      _ = _ := Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol a))
        (fun k : Cell L => amplitude k * weight x k)
  have hf : ((avgV L x:ℝ):ℂ) = (3 * ∑ k : Cell L, amplitude k * weight x k) / (L:ℂ)^2 := by
    rw [amp_sum]
    simp [avgV,meanCell,v,weight,div_eq_mul_inv]
  rw [hop,green,fft_mul,fft_apply,he,Complex.ofReal_div,hf,Complex.ofReal_ofNat]
  ring

theorem reflected_det {x : ℝ} (hx : 0 < x) (i : Cell L) (a : Axis) :
    (pen x (reflectAt (hop L) i (i+offset L a))).det =
      (pen x (hop L)).det * (pencilRatio x (localU L x) : ℂ) :=
  det_ratio _ _ (inv_hop hx) (diagonal_G x _) (diagonal_G x _) (hop_G x i a)
    (scalar_identity L hx) (by rw [localU]; ring) hx

end Defect
end Kitaev
