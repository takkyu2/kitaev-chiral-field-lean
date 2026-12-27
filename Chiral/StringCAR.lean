module

public import Chiral.SpinString

/-!
# Clifford relations and the local signs in the two-point function
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}

theorem string_comm (g : Gauge L) (i : Pin L) : Commute (stringLeg i) (sector g) := by
  have hc (q : Cell L) (a : Bool) (n : ℕ) : Commute (sector g) (around q a n) :=
    word_commute fun _ _ => (path_sector (Path.single _ _) g).symm
  have hw (p : Cell L) : Commute (wire p) (sector g) :=
    ((hc _ _ _).mul_right (hc _ _ _)).symm
  cases i with
  | inl p => exact hw p
  | inr p => exact ((hw p).mul_left (az_sector p g)).smul_left _

theorem sector_pair (g : Gauge L) (i j : Pin L) :
    star (stringLeg j) * stringLeg i * sector g =
    (signAt g (Patch.cell i) * signAt g (Patch.cell j)) • (star (leg j) * leg i * sector g) := by
  have ha : star (star (stem 0) * leg j) * sector g =
      sector g * star (star (stem 0) * leg j) := by
    have he : Commute (star (stem 0) * leg j) (sector g) := by
      have hs := congrArg star (path_sector (stem_path 0) g).eq
      rw [star_mul,star_mul,(sector_herm g).star_eq] at hs
      exact Commute.mul_left hs.symm (leg_sector g j)
    have ht := congrArg star he.eq
    rw [star_mul,star_mul (sector g),(sector_herm g).star_eq] at ht
    exact ht.symm
  have hb := congrArg star (string_sector g j)
  rw [star_mul,star_smul,star_mul,(sector_herm g).star_eq,sign_real,← ha] at hb
  have hc := congrArg star (string_comm g j).eq
  rw [star_mul,star_mul,(sector_herm g).star_eq] at hc
  rw [mul_assoc,(string_comm g i).eq,← mul_assoc,← hc,hb,Matrix.smul_mul,
    mul_assoc,← (string_comm g i).eq,string_sector,Matrix.mul_smul,← mul_assoc,← mul_assoc,
    star_mul,star_star,mul_assoc _ (stem 0) (star (stem 0)),(stem_path _).unit.2,mul_one,
    smul_smul,mul_comm (signAt _ _)]

theorem string_legs (L : ℕ) [NeZero L] : Legs (stringLeg (L := L)) where
  unit i := by
    have hu (q : Cell L) (a : Bool) (n : ℕ) : around q a n ∈ unitary (Obs L) :=
      word_unitary fun _ _ => (Path.single _ _).unit
    have hw (p : Cell L) : wire p ∈ unitary (Obs L) :=
      (unitary _).mul_mem (hu _ _ _) (hu _ _ _)
    cases i with
    | inl p => exact hw p
    | inr p =>
      have ht := (unitary (Obs L)).mul_mem (hw p) (az_reflect p).unit
      change Complex.I • (wire p * az p) ∈ unitary (Obs L)
      constructor <;> simp only [star_smul,Matrix.smul_mul,Matrix.mul_smul,ht.1,ht.2,
        smul_smul,Complex.star_def,Complex.conj_I,mul_neg,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  skew i j h := by
    have he := (loop_checks L).joint_sum
    change ∑ g : Gauge L, sector g = 1 at he
    apply_fun (· * (∑ g : Gauge L, sector g)) using by rw [he]; simp [Function.Injective]
    dsimp only
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [neg_mul,sector_pair,sector_pair,(legs L).skew i j h,neg_mul,smul_neg,mul_comm (signAt _ _)]

end Effective
end Kitaev
