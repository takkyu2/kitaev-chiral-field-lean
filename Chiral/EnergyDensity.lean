module

public import Chiral.Families

/-!
# An explicit energy-density lower bound for simultaneous fields and exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

def other (L : ℕ) [NeZero L] (a : Axis) :=
  (∑ r, pairFamily L a (a+1) r) + ∑ r, pairFamily L a (a+2) r

theorem wrong_sum : wrong L = ∑ a, other L a := by
  rw [wrong,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [other,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  fin_cases a <;> simp [Fin.sum_univ_three,pairFamily,Axis,Fin.reduceAdd,add_comm]

theorem component_sum (a : Axis) :
    component L a = (∑ r, fieldFamily L true a r) + ∑ r, fieldFamily L false a r := by
  rw [component,Fintype.sum_prod_type (fun i : Site L => σ i a)]
  simp only [Fintype.sum_bool,fieldFamily,Finset.sum_add_distrib]

def cost (t J : ℝ) (h : Triple) := (6*J^2 + 2*∑ a, h a ^2)/t

theorem cost_nonneg {t : ℝ} (ht : 0 < t) (J : ℝ) (h : Triple) : 0 ≤ cost t J h := by
  unfold cost
  positivity

theorem axis_cost (hl : Even L) {t : ℝ} (ht : 0 < t) (J v : ℝ) (a : Axis) :
    0 ≤ (4*t) • F L + (J • other L a - v • component L a) +
      ((L:ℝ)^2*((2*J^2+2*v^2)/t)) • (1:Obs L) := by
  have hu := add_nonneg (family_cost (pair_charged hl
    (show a ≠ a+1 by fin_cases a <;> decide)) ht J)
    (family_cost (pair_charged hl (show a ≠ a+2 by fin_cases a <;> decide)) ht J)
  have hv := add_nonneg (family_cost (spin_charged hl true a) ht (-v))
    (family_cost (spin_charged hl false a) ht (-v))
  apply (add_nonneg hu hv).trans_eq
  rw [other,component_sum]
  simp only [div_eq_mul_inv]
  module

theorem perturb_cost (hl : Even L) {t : ℝ} (ht : 0 < t) (J : ℝ) (h : Triple) :
    0 ≤ (12*t) • F L + perturb L J h + ((L:ℝ)^2 * cost t J h) • (1:Obs L) := by
  have he := Finset.sum_nonneg (s := Finset.univ) (fun a _ => axis_cost hl ht J (h a) a)
  apply he.trans_eq
  simp only [perturb,wrong_sum,mag,Complex.coe_smul,cost,Fin.sum_univ_three,
    div_eq_mul_inv]
  module

theorem perturbed_lower (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) {t : ℝ} (ht : 0 < t) (J : ℝ) (h : Triple) :
    (refEnergy L x y κ - slack L - (L:ℝ)^2 * cost t J h) • (1:Obs L) +
      (2*barrier-12*t) • F L ≤ total L x y J h κ := by
  have hu := flux_penalty hL hx hy hm
  have hv := perturb_cost hl ht J h
  have he := add_le_add hu hv
  rw [add_zero] at he
  rw [total,sub_smul,sub_smul (2*barrier),sub_add_sub_comm,sub_le_iff_le_add]
  convert he using 1
  abel

end Coupled
end Kitaev
