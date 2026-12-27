module

public import Chiral.LegInverse

/-!
# Wave packets of positive-energy spin modes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

variable {C : Cell L → Op d} {T R P : Op d}

structure Modes (T R P : Op d) (C : Cell L → Op d) : Prop where
  car : ∀ k l, anti (star (C k)) (C l) = if k = l ∧ amplitude k ≠ 0 then 1 else 0
  skew : ∀ k l, anti (C k) (C l) = 0
  evolution : ∀ k, action T (C k) = (energy k:ℂ) • C k
  ground : ∀ k, star (C k) * R = 0
  fixed : ∀ k, Commute (C k) P

theorem modes_exist (hu : Legs U) (hf : Silent i f) {e : ℝ}
    (ht : 0 ≤ free U e) (hr : free U e * R = 0) (hp : P.IsHermitian)
    (hc : ∀ j, Commute (U j) P) (a : Axis) :
    Modes (free U e) R P (create U f i a) where
  car := create_car hu hf a
  skew := create_zero hu hf a
  evolution := create_action hu hf e a
  ground := drop_vac hu hf ht hr a
  fixed := by
    have h (b k) : Commute (spinMode U f i a b k) P := by
      unfold spinMode transform
      apply Commute.sum_left
      intro p _
      exact ((attach_comm hp (wave_commute hc f) (hc _)).smul_left _).smul_left _
    intro k
    unfold create polarLeg
    split
    · exact Commute.zero_left _
    exact ((h false k).sub_left ((h true k).smul_left _)).smul_left _

variable (h : Modes T R P C)
include h

theorem Modes.fixed_make (w : Cell L → ℂ) : Commute (make C w) P := by
  unfold make
  exact (Commute.sum_left _ _ _ fun k _ => (h.fixed k).smul_left _).smul_left _

theorem Modes.vac_make (w : Cell L → ℂ) : star (make C w) * R = 0 := by
  simp only [make,star_smul,star_sum,Matrix.smul_mul,Finset.sum_mul,h.ground,smul_zero,
    Finset.sum_const_zero]

theorem Modes.action_make (w : Cell L → ℂ) :
    action T (make C w) = make C (fun k => w k * (energy k:ℂ)) := by
  simp only [make,map_smul,map_sum,h.evolution,smul_smul]

omit h [DecidableEq d] in
theorem make_pair (A B : Cell L → Op d) (v w : Cell L → ℂ) :
    anti (∑ k, v k • A k) (∑ l, w l • B l) =
      ∑ k, ∑ l, (v k*w l) • anti (A k) (B l) := by
  simp only [anti,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    smul_add,Finset.sum_add_distrib]
  conv_lhs => lhs; rw [Finset.sum_comm]
  simp only [mul_comm (w _) (v _)]

theorem Modes.skew_make (v w : Cell L → ℂ) : anti (make C v) (make C w) = 0 := by
  rw [make,make,anti_scale,anti_scale',make_pair]
  simp [h.skew]

def pairing (v w : Cell L → ℂ) :=
  (∑ k, if amplitude k ≠ 0 then star (v k)*w k else 0) / (L:ℂ)^2

theorem Modes.car_make (v w : Cell L → ℂ) :
    anti (star (make C v)) (make C w) = pairing v w • (1:Op d) := by
  rw [make,make,star_smul,star_inv₀,star_natCast,star_sum,anti_scale,anti_scale']
  simp only [star_smul]
  rw [make_pair (fun k => star (C k)) C (fun k => star (v k))]
  simp only [h.car,smul_ite,smul_zero,ite_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [pairing,div_eq_inv_mul,sq,Finset.sum_smul,ite_smul,zero_smul,
    _root_.mul_inv_rev,mul_smul]

end Bath

end Defect
end Kitaev
