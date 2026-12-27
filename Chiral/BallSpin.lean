module

public import Chiral.BallDecay

/-!
# Uniform bulk correlation bounds for two cell balls
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Frequency Thermal Propagation Paths WeakSpin Claim Filter Topology
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {i j : Site L} {r s : ℕ}
variable {A B R H : Obs L} {D : Frame (Space L)} {Q : Input}
variable {a F e M g u v w t z : ℝ}

open Real

def localRate (Q : Input) (M a : ℝ) :=
  min (exponent (velocity Q.K Q.J Q.h Q.κ) (M/2)) a

def localCost (Q : Input) (M F : ℝ) (r s : ℕ) :=
  prefactor r s (Propagation.strength Q.K Q.J Q.h Q.κ) (M/2) + 12*F

theorem rate_pos (Q : Input) (hM : 0 < M) (ha : 0 < a) : 0 < localRate Q M a :=
  lt_min (exponent_pos _ (half_pos hM)) ha

theorem cost_pos (Q : Input) (hM : 0 < M) (hF : 0 < F) (r s : ℕ) :
    0 < localCost Q M F r s := by
  have h := prefactor_ge r s (spin_layer 2 Q.K Q.J Q.h Q.κ).nonneg (half_pos hM).le
  unfold localCost
  linarith

theorem rate_bound (ha : 0 < a) (hF : 0 < F) (hg : 0 < g)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hb : u ≤ z) :
    prefactor r s w g * exp (-(exponent v g*u)) + 12*(F*exp (-(a*z))) ≤
      (prefactor r s w g + 12*F) * exp (-(min (exponent v g) a*u)) := by
  rw [add_mul,← mul_assoc 12]
  have hp := le_trans (by norm_num : (0:ℝ) ≤ 2) (prefactor_ge r s hw hg.le)
  apply add_le_add (mul_le_mul_of_nonneg_left _ hp)
    (mul_le_mul_of_nonneg_left _ (by positivity))
  · rw [exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hu
  rw [exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul (min_le_right _ _) hb hu ha.le

theorem at_volume (hM : 0 < M) (ha : 0 < a) (hF : 0 < F)
    (hb : SpinBand (Q.H L) Q.energy a F) (hs : Separated (Q.H L) M e)
    (hf : Diagonalizes (Q.H L) D) (hr : InBand D R)
    (hi : Local i r A) (hj : Local j s B) (hw : r ≤ L/32) :
    ‖covariance R A B‖ ≤ localCost Q M F r s *
      exp (-(localRate Q M a * outside i j r s)) * ‖A‖ * ‖B‖ := by
  have ha' := spin_layer L Q.K Q.J Q.h Q.κ
  have hv := spin_speed (L := L) Q.K Q.J Q.h Q.κ
  have hi' : Local i (L/32) A := fun _ hk => hi _ (lt_of_le_of_lt hw hk)
  have ht := (hb.2.2.2.2 D hf).2.2.2.1 i A hi'
  refine (covariance_bound hb.2.1 hb.1 hf (half_pos hM) hs.1 ha' hv hr hi hj
    (by positivity : 0 ≤ F*exp (-(a*L))) ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hd : outside i j r s ≤ L := (Nat.sub_le _ _).trans (separation_le i j)
  exact rate_bound ha hF (half_pos hM) ha'.nonneg (by positivity) (by exact_mod_cast hd)

end Clustering
end Kitaev
