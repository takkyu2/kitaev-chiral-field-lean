module

public import Chiral.SpokeTips

/-!
# The defect Hamiltonian and the Gram metric on aligned columns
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

def derivative0 (D : Ladder d) (x : Col) := (scale:ℝ)⁻¹ • drift radialChain D x
def price0 (D : Ladder d) (x : Col) :=
  derivative0 D x + (2:ℝ) • (bond0 D * ket D x)
def metric0 (D : Ladder d) (x : Col) :=
  ket D x + derivative0 D x + star0 D * ket D x

theorem ket_motion (D : Ladder d) (x : Col) :
    ket D (motion radialChain x) = (base:ℝ) • derivative0 D x := by
  rw [derivative0,drift,smul_comm (base:ℝ),smul_inv_smul₀ base_pos.ne']
  rfl

theorem ket_long (h : Moving radialChain T R P D) (hx : valid 0 x = true) :
    ket D (longitudinal x) * R = (6*(base:ℝ)) • (rootLeg D * (ket D x * R)) := by
  rw [longitudinal,ket_plus,ket_times,ket_times,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    ket_swing h (by decide) hx,ket_swing h (by decide) hx,rootLeg,crest,odd_real,
    Matrix.smul_mul,mul_comm (6:ℝ),mul_smul,smul_inv_smul₀ (by norm_num : (6:ℝ) ≠ 0),
    odd_add,odd_real,odd_real,add_mul,Matrix.smul_mul,Matrix.smul_mul,smul_add,smul_smul,
    smul_smul,← unpack,← unpack]

theorem ket_neighbor (h : Moving radialChain T R P D) (hx : valid 0 x = true) :
    ket D (neighbor x) * R = (6*(base:ℝ)) • (localTip D * (ket D x * R)) := by
  rw [neighbor,ket_plus,ket_times,add_mul,ket_long h hx,Matrix.smul_mul,ket_swing h (by decide) hx,
    localTip,add_mul,smul_add,sideLeg,odd_real,Matrix.smul_mul,smul_smul,mul_assoc,
    ← unpack,Int.cast_mul,Int.cast_ofNat]

theorem ket_toll (h : Moving radialChain T R P D) (hx : valid 0 x = true) :
    ket D (toll x) * R = (multiple:ℝ) • (price0 D x * R) := by
  rw [toll,ket_plus,ket_times,ket_times,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    ket_motion,Matrix.smul_mul,ket_flip h (neighbor_valid hx),ket_neighbor h hx,
    Matrix.mul_smul,price0,bond0]
  simp only [multiple,Int.cast_mul,Int.cast_ofNat,Matrix.smul_mul,add_mul,mul_assoc]
  module

theorem ket_metric (h : Moving radialChain T R P D) (hx : valid 0 x = true) :
    ket D (weightCol x)*R = (multiple:ℝ) • (metric0 D x * R) := by
  rw [weightCol,ket_plus,ket_plus,ket_times,ket_times,ket_times,add_mul,add_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,ket_motion,Matrix.smul_mul,
    ket_flip h (longitudinal_valid hx),ket_long h hx,Matrix.mul_smul,metric0,star0]
  simp only [multiple,Int.cast_mul,Int.cast_ofNat,Matrix.smul_mul,add_mul,mul_assoc]
  module

theorem shadow_read (he : ket D x * R = (multiple:ℝ) • (X * R)) : shadow D x * R = X * R := by
  rw [shadow,Matrix.smul_mul,he,inv_smul_smul₀ m_pos.ne']

end Defect.Spokes
end Kitaev
