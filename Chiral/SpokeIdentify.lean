module

public import Chiral.SpokePay

/-!
# Identification of the four stored residuals on the vacuum
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {D : Ladder d} {x y z w j k : Col} {n m i : ℕ}

def initial (D : Ladder d) := (2:ℝ)⁻¹ • (axis0 D + localTip D)

theorem shadow_w (h : Moving radialChain T R P D) (hw : valid 0 w = true) :
    shadow D (deltaW w) * R = (initial D - price0 D w)*R := by
  apply shadow_read
  rw [deltaW,ket_plus,ket_plus,ket_times,ket_times,add_mul,add_mul,Matrix.smul_mul,
    Matrix.smul_mul,ket_flip h good_vac,ket_neighbor h good_vac,ket_toll h hw,ket_vac,
    one_mul,initial]
  simp only [multiple,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one,Matrix.smul_mul,
    sub_mul,add_mul]
  module

theorem shadow_z (h : Moving radialChain T R P D) (hw : valid 0 w = true)
    (hz : valid 0 z = true) :
    shadow D (deltaZ w z)*R =
      (1 + (4:ℝ) • (axis0 D * ket D w) - price0 D z)*R := by
  apply shadow_read
  rw [deltaZ,ket_plus,ket_plus,ket_times,ket_times,ket_times,add_mul,add_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.smul_mul,ket_flip h hw,ket_toll h hz,ket_vac]
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one,Matrix.smul_mul,sub_mul,
    add_mul,one_mul,mul_assoc]
  module

theorem shadow_j (h : Moving radialChain T R P D)
    (hy : valid 0 (rotate 1 z) = true) (hj : valid 0 j = true) :
    shadow D (deltaJ z j)*R =
      ((2:ℝ) • metric0 D (rotate 1 z) - 1 - price0 D j)*R := by
  apply shadow_read
  rw [deltaJ,ket_plus,ket_plus,ket_times,ket_times,ket_times,add_mul,add_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,ket_metric h hy,ket_toll h hj,ket_vac]
  simp only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Matrix.smul_mul,
    sub_mul,one_mul]
  module

theorem shadow_k (h : Moving radialChain T R P D)
    (hj : valid 0 j = true) (hk : valid 0 k = true) :
    shadow D (deltaK j k)*R = ((4:ℝ) • (axis0 D * ket D j) - price0 D k)*R := by
  apply shadow_read
  rw [deltaK,ket_plus,ket_times,ket_times,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    ket_flip h hj,ket_toll h hk]
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one,Matrix.smul_mul,sub_mul,
    mul_assoc]
  module

end Defect.Spokes
end Kitaev
