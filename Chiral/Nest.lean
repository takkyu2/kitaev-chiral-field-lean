module

public import Chiral.Enlarge
public import Chiral.NumberTest

/-!
# Growing windows and their summed one-particle cost
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A : Op n}

theorem start_empty : IsStarProjection (0 : Op n) := by
  exact ⟨by change (0:Op n)*0 = 0; simp,star_zero _⟩

def next (P T : Op n) : Op n := by
  classical
  exact if h : ∃ Q, Enlarges P T Q then h.choose else P

def sweep (T : ℕ → Op n) : ℕ → Op n
  | 0 => 0
  | j+1 => next (sweep T j) (T j)

variable {ι : Type} [Fintype ι] {T : ι → ℕ → Op n}

def Tests (T : ι → ℕ → Op n) := ∀ z j, 0 ≤ T z j ∧ T z j ≤ 1

omit [Fintype ι] in
theorem Tests.project (h : Tests T) (z : ι) (j : ℕ) : IsStarProjection (sweep (T z) j) := by
  induction j with
  | zero => exact start_empty
  | succ j ih =>
    have he := enlarge ih (h z j).1 (h z j).2
    rw [sweep,next,dite_eq_left he]
    exact he.choose_spec.proj

omit [Fintype ι] in
theorem Tests.increase (h : Tests T) (z : ι) (j : ℕ) :
    Enlarges (sweep (T z) j) (T z j) (sweep (T z) (j+1)) := by
  have he := enlarge (h.project z j) (h z j).1 (h z j).2
  rw [sweep,next,dite_eq_left he]
  exact he.choose_spec

theorem Tests.sum_bound (h : Tests T) {w : ℕ → ℝ} (ha : 0 ≤ A)
    (hw : 0 ≤ w 0) (hw' : ∀ j, 10*w j ≤ w (j+1))
    (ht : ∀ j, ∑ z, T z j ≤ w j • A) (j : ℕ) :
    ∑ z, sweep (T z) (j+1) ≤ (8*w j) • A := by
  have hb (i : ℕ) := Finset.sum_le_sum (s := Finset.univ) (fun z _ => (h.increase z i).cost)
  simp only [Finset.sum_add_distrib,← Finset.smul_sum] at hb
  have wn (i : ℕ) : 0 ≤ w i := by
    induction i with
    | zero => exact hw
    | succ i ih => exact le_trans (by positivity) (hw' i)
  induction j with
  | zero =>
    have he := hb 0
    simp only [sweep,Finset.sum_const_zero,smul_zero,zero_add] at he
    exact he.trans ((smul_le_smul_of_nonneg_left (ht 0) (by norm_num)).trans
      (by rw [smul_smul]; exact smul_le_smul_of_nonneg_right (by linarith) ha))
  | succ j ih =>
    apply (hb (j+1)).trans
    apply (add_le_add (smul_le_smul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 5))
      (smul_le_smul_of_nonneg_left (ht _) (by norm_num : (0:ℝ) ≤ 4))).trans
    rw [smul_smul,smul_smul,← add_smul]
    exact smul_le_smul_of_nonneg_right (by linarith [hw' j,wn j]) ha

end Shell
end Kitaev
