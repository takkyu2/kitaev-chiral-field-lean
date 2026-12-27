module

public import Chiral.DiskRows

/-!
# The cost of rotating the low frequencies in one spatial window
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
variable {L : ℕ} [NeZero L] {r : ℕ} {p : Cell L}
variable {A B G : Op (Pin L)} {C D : Pin L → Op d} {a t u : ℝ} {c : Chart G}

theorem mixed_jets (h : Pair C D) (hg : Gᵀ = -G) (hu : 0 < u) (ha : 0 ≤ a)
    (hs : Aᵀ = A) (hA : SmallRows c A u a) (hB : SmallRows c B u a)
    (p : Cell L) (r : ℕ) (t : ℝ) :
    Jets (raised D G t) (mix C D (A*pad p r*B)) (2*area r*a^2) (16*u) := by
  intro m
  rw [mix_pad,hs,jet_smul,jet_sum,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have hd : star D = D := funext fun i => (h.right i).herm.star_eq
  have hc : star C = C := funext fun i => (h.left i).herm.star_eq
  have he (i : Pin L) :
      ‖jet (raised D G t) (row C A i * row D B i) m‖ ≤ a^2*(16*u)^m := by
    have hv := disk_jets c (pair_legs h.swap) hd hg hu hB.band ha (hB.cost i) t m
    have hw : ‖row C A i‖ ≤ a := by
      simpa [jet] using disk_jets c (pair_legs h) hc hg hu hA.band ha (hA.cost i) t 0
    rw [jet_commute (other_comm h G A t i),sq,mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul hw hv (norm_nonneg _) ha)
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans
  apply ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => he i)).trans
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (card_pins p r)
    (sq_nonneg _)) (by positivity)

omit [Nonempty d] in
omit [DecidableEq d] in
theorem mixed_average (C D : Pin L → Op d) (A B : Op (Pin L)) :
    mix C D (avg A B) = avg (mix C D A) (mix C D B) := by
  have hv (M : Op (Pin L)) (s : ℝ) : mix C D (s • M) = s • mix C D M := by
    simp only [mix,Matrix.smul_apply,smul_assoc,Finset.smul_sum]
    simp only [smul_comm (2:ℝ)⁻¹ s]
  rw [avg,hv,mix_add,avg]

theorem blend_jets (h : Pair C D) (hg : Gᵀ = -G) (hu : 0 < u) (ha : 0 ≤ a)
    (hs : Aᵀ = A) (ht : Bᵀ = B) (hA : SmallRows c A u a) (hB : SmallRows c B u a)
    (p : Cell L) (r : ℕ) (t : ℝ) :
    Jets (raised D G t) (mix C D (blend A B (pad p r))) (2*area r*a^2) (16*u) := by
  intro m
  rw [blend,mixed_average,avg,jet_smul,jet_add]
  exact avg_bound (mixed_jets h hg hu ha hs hA hB p r t m)
    (mixed_jets h hg hu ha ht hB hA p r t m)

end Shell
end Kitaev
