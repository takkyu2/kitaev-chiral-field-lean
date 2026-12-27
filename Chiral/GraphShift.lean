module

public import Chiral.GraphCore
public import Chiral.EulerEnergy

/-!
# The imaginary shifts have closed range
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AnalyticCore
open Filter
open scoped MatrixOrder

open Topology
variable {A E : Type} [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {j : A →ₗ[ℂ] E} {T : Module.End ℂ A} {x y : A} {f g : E}
variable {z : ℂ} {t s C a b : ℝ} {n k m : ℕ}

theorem rotated_real_zero (hz : conj z = -z) {u v : E}
    (hu : inner ℂ v u = inner ℂ u v) : (inner ℂ (z • v) u).re = 0 := by
  have he : conj (inner ℂ (z • v) u) = - inner ℂ (z • v) u := by
    rw [inner_conj_symm,inner_smul_right,inner_smul_left,hz,hu,neg_mul,neg_neg]
  have hc := congrArg Complex.re he
  rw [Complex.conj_re,Complex.neg_re] at hc
  linarith

theorem Symmetric.rotate (h : Symmetric j T) (hz : conj z = -z) :
    SkewDiagonal j (z • T) := by
  intro x
  rw [LinearMap.smul_apply,map_smul]
  exact rotated_real_zero hz (h x x)

def shift (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) (z : ℂ) : graph j T →ₗ[ℂ] E :=
  (z • (LinearMap.snd ℂ E E) - LinearMap.fst ℂ E E).comp (graph j T).subtype

theorem shift_apply (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) (z : ℂ) (v : graph j T) :
    shift j T z v = z • v.val.2 - v.val.1 := rfl

theorem shift_bound (h : Symmetric j T) (hz : conj z = -z) (hn : ‖z‖ = 1)
    (v : graph j T) : ‖v‖ ≤ ‖shift j T z v‖ := by
  have he : ‖shift j T z v‖^2 = ‖v.val.2‖^2 + ‖v.val.1‖^2 := by
    rw [shift_apply,norm_sub_sq (𝕜 := ℂ),norm_smul,hn,one_mul]
    have hu := rotated_real_zero hz (h.extended v.property v.property)
    change ‖v.val.2‖^2 - 2*(inner ℂ (z • v.val.2) v.val.1).re + _ = _
    rw [hu,mul_zero,sub_zero]
  change ‖v.val‖ ≤ _
  rw [Prod.norm_def]
  apply max_le <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;> rw [he] <;>
    simp only [le_add_iff_nonneg_left,le_add_iff_nonneg_right,sq_nonneg]

theorem shift_closed [CompleteSpace E] (h : Symmetric j T)
    (hz : conj z = -z) (hn : ‖z‖ = 1) :
    IsClosed ((shift j T z).range : Set E) := by
  have : IsClosed (graph j T : Set (E × E)) := closed j T
  have : CompleteSpace ↥(graph j T) := IsClosed.completeSpace_coe
  have ha : AntilipschitzWith 1 (shift j T z) := by
    refine AntilipschitzWith.of_le_mul_dist (fun x y => ?_)
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact shift_bound h hz hn _
  apply ha.isClosed_range
  exact ((uniformContinuous_snd.comp uniformContinuous_subtype_val).const_smul z).sub
    (uniformContinuous_fst.comp uniformContinuous_subtype_val)

end AnalyticCore
end Kitaev
