module

public import Chiral.FrozenFlat
public import Chiral.UnitStep

/-!
# An exact discrete divergence puts the two star centres in the same cell
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

def conveyor (x y : ℝ) (s : Cell L → ℝ) (p : Cell L) (a : Axis) :=
  s p^3 • starSlice x y cutEnergy (p+offset L a,true) a

/-- Moving the B-centred stars back to their own cells costs no total interaction. -/
def balance (x y : ℝ) (s : Cell L → ℝ) (p : Cell L) :=
  (∑ a, conveyor x y s p a) - ∑ a, conveyor x y s (p-offset L a) a

theorem balance_sum (x y : ℝ) (s : Cell L → ℝ) : (∑ p, balance x y s p) = 0 := by
  rw [show (∑ p, balance x y s p) =
    (∑ p, ∑ a, conveyor x y s p a) - ∑ p, ∑ a, conveyor x y s (p-offset L a) a by
      rw [← Finset.sum_sub_distrib]; rfl,sub_eq_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  simpa only [Equiv.coe_addRight,sub_eq_add_neg] using
    Equiv.sum_comp (Equiv.addRight (-offset L a)) (fun p => conveyor x y s p a)

def sliceCost (n : ℕ) := 9*triBill cutEnergy 1 n 2

theorem slice_env (hx : Near x) (hy : Near y) (i : Site L) (a : Axis) (n : ℕ) :
    Envelope i.1 n (starSlice x y cutEnergy i a) (sliceCost n) 1 := by
  have hh (b c : Axis) : Envelope i.1 n
      (if distinct a b c then starOrder x y cutEnergy a b c i else 0)
      (triBill cutEnergy 1 n 2) 1 := by
    have ht := tricom_env hx hy cutEnergy_pos (ends_piece i a) (ends_piece i b) (ends_piece i c) n
    split
    · exact ht
    exact (Envelope.zero _ _ _).mono zero_le_one ht.nn le_rfl
  apply (env_univ fun b => env_univ (hh b)).neg.mono zero_le_one _ le_rfl
  exact le_of_eq (by simp [sliceCost,Axis]; ring)

def balanceCost (n : ℕ) := 3*(shiftFee n*sliceCost n)+3*sliceCost n

theorem balance_env (hx : Near x) (hy : Near y) (hs : Thermal.Slow s) (p : Cell L) (n : ℕ) :
    Envelope p n (balance x y s p) (balanceCost n) 1 := by
  have he (a : Axis) : Envelope p n (conveyor x y s p a) (shiftFee n*sliceCost n) 1 :=
    ((slice_env hx hy (p+offset L a,true) a n).hop (offset_rad p a)).shrink (time_power hs _ _)
  have hf (a : Axis) : Envelope p n (conveyor x y s (p-offset L a) a) (sliceCost n) 1 := by
    rw [conveyor,sub_add_cancel]
    exact (slice_env hx hy (p,true) a n).shrink (time_power hs _ _)
  simpa only [balance,balanceCost,show Fintype.card Axis = 3 by simp [Axis],Nat.cast_ofNat]
    using (env_univ he).sub (env_univ hf)

def balanceError := 3*(192*sliceCost 0)

theorem balance_error (hx : Near x) (hy : Near y) (hs : Thermal.Slow s) (p : Cell L) :
    FlatError (s p^3 • starAtEdge x y cutEnergy p - balance x y s p)
      (s p^3 • layout (join (fieldStar x y)) L p) balanceError := by
  have he (a : Axis) :
      (L:ℝ)*‖conveyor x y s (p-offset L a) a - s p^3 • starSlice x y cutEnergy (p,true) a‖ ≤
        192*sliceCost 0 := by
    rw [conveyor,sub_add_cancel,← sub_smul,norm_smul,Real.norm_eq_abs,← mul_assoc]
    have hh := power_step hs (back_rad p a) 3
    rw [abs_sub_comm] at hh
    exact mul_le_mul (hh.trans (by norm_num)) (slice_env hx hy (p,true) a 0).norm
      (norm_nonneg _) (by norm_num)
  apply FlatError.of_norm
  change (L:ℝ)*‖_ - s p^3 • (responseStar x y cutEnergy (p,false) +
    responseStar x y cutEnergy (p,true))‖ ≤ _
  rw [balance,starAtEdge,smul_add,smul_add,← starSlice_sum (x := x) (y := y)
      (w := cutEnergy) (p,true),Finset.smul_sum,Finset.smul_sum]
  have hu : (L:ℝ)*‖∑ a, (conveyor x y s (p-offset L a) a -
      s p^3 • starSlice x y cutEnergy (p,true) a)‖ ≤ balanceError := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg L)).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum fun a _ => he a).trans
    simp [balanceError,Axis,nsmul_eq_mul]
  rw [Finset.sum_sub_distrib] at hu
  convert hu using 3
  unfold conveyor
  abel

end PlaneSpin
end Kitaev
