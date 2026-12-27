module

public import Chiral.MatrixRoot
public import Chiral.Transfer

/-!
# Relating the zero-field trace energy to singular values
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


open MeasureTheory Set

theorem magnitude_trace (A : Op ι) : tr (magnitude A) = sumSingular A := by
  let h := (posSemidef_conjTranspose_mul_self A).isHermitian
  let U : Op ι := h.eigenvectorUnitary
  have hu : U ∈ unitary (Op ι) := h.eigenvectorUnitary.property
  have he : star A * A = dress U (rd (sqvals A)) := h.spectral_theorem
  rw [magnitude,he,dress_sqrt hu (sqvals_nonneg A),tr_dress hu,tr_rd]
  rfl

theorem singular_star (A : Op ι) : sumSingular (star A) = sumSingular A := by
  apply mul_left_cancel₀ pi_pos.ne'
  rw [← (freq_integral _).2,← (freq_integral _).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [freq,freq,ld,ld,pen_det_star (pow_pos ht 2).ne']

theorem block_pos {A B : Op ι} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ fromBlocks A 0 0 B := by
  obtain ⟨X,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  obtain ⟨Y,hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  rw [hx,hy]
  simpa only [star_eq_conjTranspose,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add] using
      (star_mul_self_nonneg (fromBlocks X 0 0 Y))

theorem link_root (A : Op ι) :
    magnitude (link A) = fromBlocks (magnitude (star A)) 0 0 (magnitude A) := by
  unfold magnitude
  apply CFC.sqrt_unique
  · simp only [fromBlocks_multiply,mul_zero,zero_mul,zero_add,add_zero,
      star_star,link_star,link_product]
    rw [CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg A),
      CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg A)]
  exact block_pos (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)

omit [DecidableEq ι] in
theorem block_trace (A B C D : Op ι) :
    tr (fromBlocks A B C D) = tr A + tr D := by
  simp [tr,trace,Fintype.sum_sum_type]

theorem energy_zero (x y : ℝ) (X Y : Op ι) :
    energy x y 0 X Y = -sumSingular (1 + x • X + y • Y) := by
  rw [energy,generator,zero_smul,add_zero,kinetic_link,link_root,block_trace,
    magnitude_trace,magnitude_trace,singular_star]
  ring

theorem mag_cont : Continuous (magnitude (d := ι)) :=
  CFC.continuousOn_sqrt.comp_continuous (continuous_id.star.mul continuous_id)
    (fun A => star_mul_self_nonneg A)

theorem singular_cont : Continuous (sumSingular (d := ι)) := by
  rw [show sumSingular (d := ι) = fun A => tr (magnitude A) by
    funext A; exact (magnitude_trace A).symm]
  unfold tr
  exact Complex.continuous_re.comp (mag_cont (ι := ι)).matrix_trace

theorem energy_zero_av (x y : ℝ) (X Y : Op ι) :
    av (fun w : ℂ => av (fun z : ℂ => energy x y 0 (z • X) (w • Y))) =
      -twistEnergy X Y x y := by
  simp only [energy_zero,smul_comm x,smul_comm y,
    show ∀ z w : ℂ, (1 : Op ι) + z • x • X + w • y • Y =
      1 + w • y • Y + z • x • X from fun _ _ => by abel]
  have hn (g : ℂ → ℝ) : av (fun z => -g z) = -av g := by
    simpa only [neg_one_mul] using av_mul g (-1)
  simp only [hn]
  rfl

end Matter
end Kitaev
