module

public import Chiral.DuoSum

/-!
# Fixed-depth iteration of the time-ordered integral equation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}
variable {G : Terms d} {g : ℝ}
variable {N : ℕ → ℕ} {U V : ℕ → Items d}

def iterate (N : ℕ → ℕ) (U : ℕ → Items d) : ℕ → ℕ → Items d
  | 0 => fun _ => 0
  | k+1 => fun j => 1 + partialMean N (fun i => U i * iterate N U k i) j

theorem iterate_uniform (hu : Uniform U) (hb : ∀ j n z, ‖U j n z‖ ≤ b)
    (N : ℕ → ℕ) (k : ℕ) :
    Uniform (iterate N U k) ∧ ∃ a : ℝ, ∀ j n z, ‖iterate N U k j n z‖ ≤ a := by
  have h₀ := (norm_nonneg _).trans (hb 0 0 false)
  induction k with
  | zero =>
    exact ⟨fun _ => zero_match d,0,by simp [iterate]⟩
  | succ k ih =>
    obtain ⟨hh,a,ha⟩ := ih
    have he (i n z) : ‖(U i * iterate N U k i) n z‖ ≤ b*a :=
      (norm_mul_le _ _).trans (mul_le_mul (hb i n z) (ha i n z) (norm_nonneg _) h₀)
    have hm := (hu.mul hh).partialMean he N
    refine ⟨fun f => (one_match _).add (hm f),1+b*a,?_⟩
    intro j n z
    simp only [iterate,Pi.add_apply,Pi.one_apply]
    apply (norm_add_le _ _).trans
    rw [norm_one]
    exact add_le_add le_rfl (mean_bound (fun i => he i n z) (min_le_right j (N n)))

theorem iterate_step (hj : s < N k) (U : ℕ → Items d) (m : ℕ) (z : Bool) :
    iterate N U (m+1) (s+1) k z = iterate N U (m+1) s k z +
      (N k:ℝ)⁻¹ • (U s k z * iterate N U m s k z) := by
  simp only [iterate,partialMean,Pi.add_apply,Pi.mul_apply,
    min_eq_left hj.le,min_eq_left (Nat.succ_le_of_lt hj),Finset.sum_range_succ,smul_add,add_assoc]

structure Recurs (N : ℕ → ℕ) (U V : ℕ → Items d) : Prop where
  init : V 0 = 1
  size : ∀ n z j, j ≤ N n → ‖V j n z‖ ≤ 1
  step : ∀ n z j, j < N n → V (j+1) n z =
    V j n z + (N n:ℝ)⁻¹ • (U j n z * V j n z)

theorem Recurs.error (h : Recurs N U V) (hb : ∀ j n z, ‖U j n z‖ ≤ b)
    (n : ℕ) (z : Bool) (m j : ℕ) (hj : j ≤ N n) :
    ‖V j n z - iterate N U m j n z‖ ≤
      (1/2:ℝ)^m * (1 + 2*b*(N n:ℝ)⁻¹)^j := by
  have h₀ := (norm_nonneg _).trans (hb 0 0 false)
  induction j generalizing m with
  | zero =>
    cases m
    · simpa [iterate] using h.size n z 0 (Nat.zero_le _)
    simp [iterate,partialMean,h.init]
  | succ j ih =>
    have hj' := (Nat.le_of_succ_le hj)
    cases m with
    | zero =>
      simp only [iterate,Pi.zero_apply,sub_zero,pow_zero,one_mul]
      exact (h.size _ _ _ hj).trans (one_le_pow₀ (by exact le_add_of_nonneg_right (by positivity)))
    | succ m =>
      rw [h.step n z j hj,iterate_step hj,add_sub_add_comm,← smul_sub,← mul_sub]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      apply (add_le_add (ih _ hj') (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul (hb _ _ _) (ih m hj') (norm_nonneg _) h₀)) (by positivity))).trans_eq
      rw [pow_succ,pow_succ _ j]
      ring

theorem Recurs.final (h : Recurs N U V) (hu : Uniform U) (hb : ∀ j n z, ‖U j n z‖ ≤ b)
    (hn : ∀ n, 0 < N n) : Matches (picked V N) := by
  have h₀ := (norm_nonneg _).trans (hb 0 0 false)
  apply approximate ⟨1,zero_le_one,fun n z => h.size n z (N n) le_rfl⟩
  intro ε he
  have ht : Tendsto (fun m : ℕ => (1/2:ℝ)^m * Real.exp (2*b)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (Real.exp (2*b))
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨_,(iterate_uniform hu hb N m).1 N,Eventually.of_forall fun n z => ?_⟩
  apply (h.error hb n z m _ le_rfl).trans
  apply le_trans _ hm.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : (0:ℝ) < N n := by exact_mod_cast hn n
  apply (pow_le_pow_left₀ (by positivity)
    (show 1 + 2*b*(N n:ℝ)⁻¹ ≤ Real.exp (2*b*(N n:ℝ)⁻¹) by
      rw [add_comm]; exact Real.add_one_le_exp _) (N n)).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

end SpinLimit
end Kitaev
