module

public import Chiral.RowFilter

/-!
# Energy denominators from the fourth level up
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

def ray (H : Op d) (F : Frame d) (s : ℝ) :=
  spectral F (fun i => if i.val < 3 then 0 else (val H i-s)⁻¹)

theorem above (hh : H.IsHermitian) (hs : s+g ≤ E H 4) {i : Idx d} (hi : ¬ i.val < 3) :
    g ≤ val H i-s :=
  le_sub_iff_add_le'.mpr (hs.trans (E_mono hh (by norm_num) (by omega) i.isLt))

theorem ray_size (hh : H.IsHermitian) (F : Frame d) (hg : 0 < g) (hs : s+g ≤ E H 4) :
    ‖ray H F s‖ ≤ g⁻¹ := by
  apply spectral_le F (by positivity)
  intro i
  split
  · rw [abs_zero]; positivity
  next hi =>
    have he := above hh hs hi
    rw [abs_inv,abs_of_pos (hg.trans_le he)]
    simpa only [one_div] using one_div_le_one_div_of_le hg he

theorem ray_identity (hh : H.IsHermitian) (hf : Diagonalizes H F) (hs : s < E H 4) :
    ray H F s * (1-band F) = ray H F s ∧
    ray H F s * (H - s • (1:Op d)) = 1-band F := by
  have extn {A B : Op d} (h : ∀ i, A * pure (F i) = B * pure (F i)) : A = B := by
    simpa only [← Finset.mul_sum,sum_pure,mul_one] using
      (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i))
  constructor
  · apply extn
    intro i
    rw [mul_assoc,sub_mul,one_mul,first_mul]
    split
    · next hi => rw [sub_self,mul_zero,ray,spectral_mul,ite_eq_left hi,zero_smul]
    rw [sub_zero]
  apply extn
  intro i
  rw [mul_assoc,sub_mul,block_l hf,Matrix.smul_mul,one_mul,← sub_smul,Matrix.mul_smul,
    ray,spectral_mul,sub_mul,one_mul,first_mul]
  split
  · rw [zero_smul,smul_zero,sub_self]
  next hi =>
    have hl : s < val H i := hs.trans_le (E_mono hh (by norm_num) (by omega) i.isLt)
    rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr hl.ne'),one_smul,sub_zero]

theorem ray_measure (hh : H.IsHermitian) (hf : Diagonalizes H F) (hg : 0 < g)
    (hs : s+g ≤ E H 4) (hy : K * Y = s • Y) :
    (1-band F)*Y = ray H F s * ((1-band F)*(H-K)*Y) := by
  obtain ⟨he,hr⟩ := ray_identity hh hf (by linarith : s < E H 4)
  conv_lhs => lhs; rw [← hr]
  rw [← mul_assoc,← mul_assoc,he,mul_assoc,mul_assoc,sub_mul,sub_mul,
    Matrix.smul_mul,one_mul,hy]

end Thermal
end Kitaev
