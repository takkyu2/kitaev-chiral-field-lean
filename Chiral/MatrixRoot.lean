module

public import Chiral.Generator
public import Chiral.Concentration

/-!
# Local functional calculus by matching matrix powers
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Matter
open FluxBound Bloch Real
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open LocalMoment

variable {A B U : Op ι} {d : ι → ℝ} {c : ℝ}

theorem sqrt_upper (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : ‖A-B‖ ≤ c) :
    CFC.sqrt A ≤ CFC.sqrt B + √c • (1 : Op ι) := by
  have hc' := (norm_nonneg _).trans hc
  have he : A - B ≤ c • (1 : Op ι) := by
    have hh := IsSelfAdjoint.le_algebraMap_norm_self (A-B)
      (ha.isSelfAdjoint.sub hb.isSelfAdjoint)
    rw [Algebra.algebraMap_eq_smul_one] at hh
    exact hh.trans (smul_le_smul_of_nonneg_right hc zero_le_one)
  have hp := CFC.sqrt_nonneg B
  have hi : 0 ≤ CFC.sqrt B + √c • (1 : Op ι) :=
    add_nonneg hp (smul_nonneg (sqrt_nonneg _) zero_le_one)
  have hs : B + c • (1 : Op ι) ≤ (CFC.sqrt B + √c • (1 : Op ι))^2 := by
    simp only [sq,add_mul,mul_add,CFC.sqrt_mul_sqrt_self _ hb,Matrix.mul_smul,
      Matrix.smul_mul,mul_one,one_mul,smul_smul,Real.mul_self_sqrt hc']
    have ht := smul_nonneg (sqrt_nonneg c) hp
    rw [← sub_nonneg, show (B + √c • CFC.sqrt B)
        + (√c • CFC.sqrt B + c • (1 : Op ι)) - (B + c • (1 : Op ι)) =
        √c • CFC.sqrt B + √c • CFC.sqrt B by abel]
    exact add_nonneg ht ht
  exact (CFC.sqrt_le_sqrt A _ ((sub_le_iff_le_add'.mp he).trans hs)).trans_eq (CFC.sqrt_sq _ hi)

theorem root_distance (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : ‖A-B‖ ≤ c) (i : ι) :
    |atD (CFC.sqrt A) i - atD (CFC.sqrt B) i| ≤ √c := by
  have hh := atD_mono (sqrt_upper ha hb hc) i
  have h := atD_mono (sqrt_upper hb ha ((norm_sub_rev _ _).le.trans hc)) i
  simp [atD] at h hh ⊢
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem atD_dressed (U : Op ι) (d : ι → ℝ) (i : ι) :
    atD (dress U (rd d)) i = ∑ j, ‖U i j‖^2 * d j := by
  rw [atD,dress,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rd,mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,mul_right_comm,
    Complex.star_def,Complex.mul_conj,Complex.re_mul_ofReal,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem dress_pow (hu : U ∈ unitary (Op ι)) (d : ι → ℝ) (n : ℕ) :
    (dress U (rd d))^n = dress U (rd (fun i => d i ^ n)) := by
  induction n with
  | zero => simp [rd_const,dress_one hu]
  | succ n ih =>
    simp only [pow_succ,ih,← dress_mul hu,rd_mul]

theorem dress_sqrt (hu : U ∈ unitary (Op ι)) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (dress U (rd d)) = dress U (rd (fun i => √(d i))) := by
  apply CFC.sqrt_unique
  · rw [← dress_mul hu,rd_mul]
    simp only [Real.mul_self_sqrt (hd _)]
  exact dress_nonneg _ (rd_pos fun _ => sqrt_nonneg _)

theorem spectral_measure (ha : 0 ≤ A) (i : ι) :
    ∃ x a : ι → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ a j) ∧
      (∀ n : ℕ, atD (A^n) i = ∑ j, a j * x j^n) ∧
      atD (CFC.sqrt A) i = absSum x a := by
  obtain ⟨W,hw,e,he⟩ := spectral_rd (nonneg_iff_posSemidef.mp ha).isHermitian
  have hd : 0 ≤ rd e := by
    rw [← dress_cancel' hw (rd e),← he]
    exact dress_nonneg _ ha
  have h (j : ι) : 0 ≤ e j := by simpa [atD,rd] using atD_mono hd j
  refine ⟨e,(fun j => ‖W i j‖^2),h,fun _ => sq_nonneg _,fun n => ?_,?_⟩
  · rw [he,dress_pow hw,atD_dressed]
  rw [he,dress_sqrt hw h,atD_dressed,absSum]

theorem mass_distance [Nonempty ι] {x y κ : ℝ} {X Y : Op ι}
    (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) (i : ι ⊕ ι) :
    |atD (magnitude (generator x y κ X Y)) i - atD (magnitude (generator x y 0 X Y)) i| ≤
      √(84*|κ|) := by
  have h (c : ℝ) : 0 ≤ (generator x y c X Y)^2 := by
    simpa only [generator_star,sq] using star_mul_self_nonneg (generator x y c X Y)
  simpa only [magnitude,generator_star,sq] using
    root_distance (h κ) (h 0) (square_distance hx hy hk hX hY) i

end Matter
end Kitaev
