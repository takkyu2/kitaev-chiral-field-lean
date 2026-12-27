module

public import Chiral.WatchFlow

/-!
# The right generator in the interaction picture
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

open NormedSpace

def moving (A Y : Obs L) (t : ℝ) := exp (t • (A+Y)) * star (exp (t • A))

theorem moving_action (h : star A = -A) (t : ℝ) (Y : Obs L) :
    dress (exp (t • A)) Y = flow A (-t) Y := by
  simp only [flow,dress,star_exp,star_smul,star_trivial t,h,neg_smul,smul_neg,neg_neg]

theorem moving_motion (ha : star A = -A) (hy : star Y = -Y) :
    Motion (moving A Y) (fun u => flow A (-u) Y) := by
  have hz : star (A+Y) = -(A+Y) := by rw [star_add,ha,hy,neg_add]
  refine ⟨by simp [moving],fun u => Submonoid.mul_mem _ (exp_unit hz u) (star_unit (exp_unit ha u)),
    fun u => ?_,fun u => ?_⟩
  · rw [← moving_action ha,dress,star_mul,star_star,star_mul,hy,neg_mul,mul_neg,mul_assoc]
  have hc := hasDerivAt_exp_smul_const (A+Y) u
  have hd := (hasDerivAt_exp_smul_const A u).star
  have hm (Z V : Obs L) (hv : V ∈ unitary (Obs L)) :
      (Z * star V) * dress V Y = Z * (A+Y) * star V + Z * star (V * A) := by
    rw [dress,← mul_assoc,← mul_assoc,mul_assoc Z (star V) V,hv.1,mul_one,star_mul,ha]
    noncomm_ring
  rw [moving,← moving_action ha,hm _ _ (exp_unit ha u)]
  exact hc.mul hd

theorem moving_split (ha : star A = -A) (hy : star Y = -Y) (t : ℝ) (X : Obs L) :
    flow (A+Y) t X = flow A t (dress (star (moving A Y t)) X) := by
  have hz : star (A+Y) = -(A+Y) := by rw [star_add,ha,hy,neg_add]
  have hs (Z V : Obs L) (hv : V ∈ unitary (Obs L)) :
      dress (star Z) X = dress (star V) (dress (star (Z * star V)) X) := by
    rw [star_mul,star_star]
    have he : dress (V * star Z) X = dress V (dress (star Z) X) := by
      simp only [dress,star_mul,mul_assoc]
    rw [he,dress_cancel' hv]
  rw [flow_dress hz,flow_dress ha,moving]
  exact hs _ _ (exp_unit ha _)

theorem moving_spin (ha : A.IsHermitian) (hy : Y.IsHermitian) :
    Motion (moving ((-Complex.I) • A) ((-Complex.I) • Y))
      (fun t => (-Complex.I) • evolve A (-t) Y) := by
  have hh := moving_motion (skew_time ha) (skew_time hy)
  simpa only [evolve,flow,Matrix.mul_smul,Matrix.smul_mul] using hh

theorem moving_full (ha : A.IsHermitian) (hy : Y.IsHermitian) (t : ℝ) (X : Obs L) :
    evolve (A+Y) t X = evolve A t
      (dress (star (moving ((-Complex.I) • A) ((-Complex.I) • Y) t)) X) := by
  rw [evolve,smul_add]
  exact moving_split (skew_time ha) (skew_time hy) t X

end Scale
end Kitaev
