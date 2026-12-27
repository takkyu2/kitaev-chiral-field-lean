module

public import Chiral.Regions

/-!
# A uniform cost of the exponential tail on a two-dimensional torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

open Real

def bill (n : ℕ) := 16 * ((n:ℝ)+1)^2 * exp (-(1/2:ℝ)*n)
def totalBill := ∑' n, bill n

theorem bill_sum : Summable bill := by
  have hh (p : ℕ) := summable_pow_mul_exp_neg_nat_mul p (show 0 < (1/2:ℝ) by norm_num)
  apply (((hh 2).add ((hh 1).mul_left 2) |>.add (hh 0)).mul_left 16).congr
  intro n
  unfold bill; ring

theorem bill_nonneg : 0 ≤ totalBill := tsum_nonneg fun n => by unfold bill; positivity

theorem area_cost (p : Cell L) (T : Finset (Index (Site L))) :
    ∑ j ∈ T, exp (-(1/2:ℝ)*rad p j.1.1) ≤ totalBill := by
  let d (j : Index (Site L)) := rad p j.1.1
  let f (n : ℕ) := exp (-(1/2:ℝ)*n)
  have hh (j) (hj : j ∈ T) : d j ∈ T.image d := Finset.mem_image_of_mem d hj
  rw [← Finset.sum_fiberwise_of_maps_to' hh f]
  apply le_trans _ (bill_sum.sum_le_tsum (T.image d) (fun n _ => by unfold bill; positivity))
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (T.filter (fun j => d j = n)) ⊆ region p n :=
    fun j hj => region_mem.mpr (Finset.mem_filter.mp hj).2.le
  have hb := (Finset.card_le_card hc).trans (region_card p n)
  unfold bill f
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (exp_pos _).le

def poly (p : ℕ) := 4^p * (p.factorial:ℝ)

theorem poly_pos (p : ℕ) : 0 < poly p := by unfold poly; positivity

theorem damp (p : ℕ) {x : ℝ} (hx : 0 < x) :
    exp (-(x/4)) ≤ poly p / x^p := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_le_div_iff₀ (exp_pos _) (by positivity : 0 < x^p)).mpr
  have he := (div_le_iff₀ (by positivity : 0 < (p.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (x/4) (by positivity) p)
  rw [div_pow,div_le_iff₀ (by positivity : (0:ℝ) < 4^p)] at he
  exact (one_mul _).le.trans (he.trans_eq (by unfold poly; ring))

end Propagation
end Kitaev
