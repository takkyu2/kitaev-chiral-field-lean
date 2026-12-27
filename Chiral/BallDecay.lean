module

public import Chiral.BallFermi

/-!
# Connected correlations of arbitrary local spin operators in a mixed band state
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

def covariance (R A B : Obs L) := mean R (A*B) - mean R A * mean R B

theorem covariance_le (hr : State R) (A B : Obs L) :
    ‖covariance R A B‖ ≤ 2*‖A‖*‖B‖ := by
  rw [covariance,← remove_mean]
  exact (norm_mean_le hr _).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (remove_norm hr _) (norm_nonneg _)))

theorem local_center (R : Obs L) (hi : Local i r A) : Local i r (removeMean R A) :=
  hi.sub fun k _ b => (Commute.one_left (σ k b)).smul_left _

theorem covariance_bound (hd : 4 ≤ Fintype.card (Space L)) (hh : H.IsHermitian)
    (hf : Diagonalizes H D) (hg : 0 < g) (hgap : g ≤ E H 4 - E H 3)
    (ha : Layer H 1 a) (hv : Speed H 1 v) (hr : InBand D R)
    (hi : Local i r A) (hj : Local j s B) (hw : 0 ≤ w)
    (he : ∃ c : ℂ, ‖band D*A*band D - c • band D‖ ≤ w*‖A‖) :
    ‖covariance R A B‖ ≤ (prefactor r s a g * exp (-(exponent v g * outside i j r s)) +
      12*w) * ‖A‖ * ‖B‖ := by
  by_cases hz : outside i j r s = 0
  · rw [hz,Nat.cast_zero,mul_zero,neg_zero,exp_zero,mul_one]
    apply (covariance_le hr.1 A B).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right
      ((prefactor_ge _ _ ha.nonneg hg.le).trans (le_add_of_nonneg_right (by positivity)))
      (norm_nonneg _)
  obtain ⟨c,he⟩ := he
  have hu : 0 < (outside i j r s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have ht (t : ℝ) : ‖bracket B (evolve H t (removeMean R A))‖ ≤
      64*((s:ℝ)+1)^2 * ‖B‖ * ‖A‖ * exp (v*|t| - outside i j r s) := by
    apply (cone_bound hh hv (local_center R hi) hj (Nat.pos_of_ne_zero hz) t).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (remove_norm hr.1 A)
      (by positivity : 0 ≤ 32*((s:ℝ)+1)^2 * ‖B‖)).trans_eq (by ring)
  rw [covariance,← remove_mean,← hr.1.compress (band_proj D).isSelfAdjoint hr.2]
  exact (norm_mean_le hr.1 _).trans (Clustering.fermi_bound hd hh hf hg hgap hu
    ha.nonneg (norm_nonneg _) (remove_norm hr.1 A)
    ((remove_band hr he).trans_eq (by ring))
    (by rw [remove_bracket]; exact energy_bound ha hi) ht)

end Clustering
end Kitaev
