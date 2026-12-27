module

public import Chiral.PlaneLimit

/-!
# Convergence of every moment without a gap or a zero-mode convention
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

open Polynomial

def integratePoly (u : Polynomial ℝ) (p : Point) :=
  meanCell (fun k : Cell p.side => u.eval (bandSq k))

theorem integrate_limit (u : Polynomial ℝ) : HasLimit (integratePoly u) := by
  induction u using Polynomial.induction_on' with
  | add u v hu hv =>
    apply identical (hu.add hv)
    filter_upwards with p
    simp only [integratePoly,eval_add,Defect.mean_add]
  | monomial n a =>
    apply identical (constant (a * (moment n:ℝ)))
    filter_upwards [at_size (n+1)] with p hp
    simp only [integratePoly,eval_monomial,mean_scale,moment_eq (show n < p.side by omega)]

theorem smear_limit (k n : ℕ) : HasLimit (fun p => smear p.side n k) := by
  apply identical (integrate_limit ((Polynomial.X * Polynomial.C (1/9:ℝ))^k * cutoff n))
  filter_upwards with p
  simp only [integratePoly,eval_mul,eval_pow,eval_X,eval_C,smear,mul_one_div]

theorem small_central {ε : ℝ} (he : 0 < ε) : ∃ n : ℕ, 0 < n ∧ central n ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε^2)
  have hl : 0 < (n:ℝ) := lt_trans (by positivity) hn
  refine ⟨n,by exact_mod_cast hl,le_of_sq_le_sq ?_ he.le⟩
  apply le_of_mul_le_mul_left _ hl
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith only [hn,central_le n,sq_nonneg (central n)]

theorem radial_limit (j : ℕ) : HasLimit (fun p => radial p.side j) := by
  by_cases hh : j % 2 = 0
  · apply identical (constant ((moment (j/2):ℝ) / (9:ℝ)^(j/2)))
    filter_upwards [at_size (j+1)] with p hp
    rw [← radial_even (L := p.side) (by omega : j/2 < p.side),show 2*(j/2) = j by omega]
  apply from_approx
  intro ε he
  obtain ⟨n,hn,hc⟩ := small_central he
  refine ⟨_,smear_limit (j/2) n,?_⟩
  filter_upwards with p
  rw [Real.norm_eq_abs]
  have h := smear_error p.side hn (j/2)
  rw [oddMean,show 2*(j/2)+1 = j by omega] at h
  exact h.trans hc

def covered (L : ℕ) [NeZero L] (j : ℕ) :=
  meanCell (fun k : Cell L => if amplitude k ≠ 0 then energyFrac k ^ j else 0)

theorem covered_limit (j : ℕ) : HasLimit (fun p => covered p.side j) := by
  apply from_approx
  intro ε he
  refine ⟨_,radial_limit j,?_⟩
  filter_upwards [small 4 he] with p hp
  have h := removed p.side (.radial false) j
  have ht : 2 / (p.side:ℝ)^2 ≤ 4 / (p.side:ℝ) := by
    have hn : 1 ≤ (p.side:ℝ) := by exact_mod_cast (show 1 ≤ p.side from NeZero.one_le)
    have := Lpos p.side
    field_simp
    linarith
  have hv : covered p.side j = mu p.side (.radial false) j := by
    rw [covered,mu]
    apply congrArg meanCell
    funext k
    simp [weightAt,window]
  rw [hv,Real.norm_eq_abs,abs_sub_comm]
  rw [uncut_eq] at h
  exact (h.trans ht).trans hp.le

end Plane

end Defect
end Kitaev
