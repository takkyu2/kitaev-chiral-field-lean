module

public import Chiral.DriveTerms

/-!
# A common time mesh and explicit diagonalization choice
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Frequency Scale Thermal Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {M : Drive} {j k n : ℕ} {g t u c b ε : ℝ}
variable {R H : Obs L} {D F : Frame (Space L)}

def atTime (M : Drive) (L : ℕ) [NeZero L] (t : ℝ) : Obs L :=
  put M.path (fun _ => t)

theorem atTime_herm (M : Drive) (hL : 2 ≤ L) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (atTime M L t).IsHermitian :=
  (M.regular hL).hermitian (uniform_slow _ ht)

theorem atTime_layer (M : Drive) (hL : 2 ≤ L) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Layer (atTime M L t) 1 M.bill :=
  (M.regular hL).layer (uniform_slow _ ht)

theorem atTime_speed (M : Drive) (hL : 2 ≤ L) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Speed (atTime M L t) 1 (pace M.bill) := by
  simpa only [pace,Nat.cast_one,mul_one,one_mul] using
    (atTime_layer M hL ht).speed (μ := 1) zero_le_one

def base (H : Obs L) : Frame (Space L) := by
  classical
  exact if h : H.IsHermitian then (low3_spec h).choose
    else (low3_spec (show (0:Obs L).IsHermitian by simp [IsHermitian])).choose

theorem base_spec (h : H.IsHermitian) : Diagonalizes H (base H) ∧ low3 H = band (base H) := by
  rw [base,dite_eq_left h]
  exact (low3_spec h).choose_spec

def mark (k j : ℕ) : ℝ := (j:ℝ) / k
def before (k j : ℕ) := mark k (min j (k-1))
def after (k j : ℕ) := mark k (min j (k-1)+1)

theorem mark_bound (hj : j ≤ k) : mark k j ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)⟩

theorem before_bound (k j : ℕ) : before k j ∈ Set.Icc (0:ℝ) 1 :=
  mark_bound ((min_le_right _ _).trans (Nat.sub_le _ _))

theorem after_bound (hk : 0 < k) (j : ℕ) : after k j ∈ Set.Icc (0:ℝ) 1 :=
  mark_bound (by omega)

theorem stride (k j : ℕ) : after k j - before k j = (k:ℝ)⁻¹ := by
  rw [after,before,mark,mark,Nat.cast_succ]
  ring

theorem change (M : Drive) (hL : 2 ≤ L) (hk : 0 < k) (j : ℕ) (q : Cell L) :
    Piece (q,false) 1 (M.path q (after k j) - M.path q (before k j)) (M.bill * (k:ℝ)⁻¹) := by
  have h := M.regular hL
  refine ⟨(h.atCell q _ (after_bound hk j)).loc.sub (h.atCell q _ (before_bound k j)).loc,
    (h.lip q _ _ (before_bound k j) (after_bound hk j)).trans_eq ?_⟩
  rw [stride,abs_of_nonneg (by positivity)]

theorem increment (M : Drive) (hL : 2 ≤ L) (hk : 0 < k) (j : ℕ) :
    Layer (atTime M L (after k j) - atTime M L (before k j)) 1 (M.bill * (k:ℝ)⁻¹) :=
  ⟨_,by rw [atTime,atTime,put,put,Finset.sum_sub_distrib],change M hL hk j⟩

end SpinLimit
end Kitaev
