module

public import Chiral.AreaSum
public import Chiral.CutoffMap

/-!
# Control of the lost norm inside a time window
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
variable {v g b : ℝ} {F : Frame (Space L)}

theorem light_window (ha : A.IsHermitian) (hv : Speed A 1 v) (hV : Local i s V)
    (hs : 8*s ≤ r+1) {t : ℝ} (ht : |t| ≤ ((r:ℝ)+1)/(8*(v+1))) :
    ‖loss i r (evolve A t V)‖ ≤ 2 * ‖V‖ * exp (-(((r:ℝ)+1)/4)) * totalBill := by
  have hn := hv.nonneg
  have hh : 8*(s:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hs
  have he := (le_div_iff₀ (by positivity : 0 < 8*(v+1))).mp ht
  apply (loss_bracket _ _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (area_cost i.1 (region i.1 r)ᶜ)
    (by positivity : 0 ≤ 2*‖V‖ * exp (-(((r:ℝ)+1)/4))))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hd : (r:ℝ) + 1 ≤ rad i.1 j.1.1 := by
    rw [Finset.mem_compl,region_mem] at hj
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hj)
  apply (cone ha hv zero_le_one hV t j).trans
  rw [mul_assoc (2 * ‖V‖),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith [abs_nonneg t]

def front (v : ℝ) := 8*(v+1)
def early (p : ℕ) (r : ℕ) (a : ℝ) := 2*a * totalBill * poly p / ((r:ℝ)+1)^p
def late (p : ℕ) (r : ℕ) (v a : ℝ) := 2*a * (front v)^p / ((r:ℝ)+1)^p

theorem early_nn (p r : ℕ) {a : ℝ} (h : 0 ≤ a) : 0 ≤ early p r a := by
  have := bill_nonneg
  have := poly_pos p
  unfold early; positivity

theorem late_nn (p r : ℕ) (hv : 0 ≤ v) {a : ℝ} (h : 0 ≤ a) : 0 ≤ late p r v a := by
  unfold late front; positivity

theorem dynamic_loss (ha : A.IsHermitian) (hv : Speed A 1 v) (hV : Local i s V)
    (hs : 8*s ≤ r+1) (p : ℕ) (t : ℝ) :
    ‖loss i r (evolve A t V)‖ ≤ early p r ‖V‖ + late p r v ‖V‖ * |t|^p := by
  have hn := hv.nonneg
  have hf : 0 < front v := by unfold front; positivity
  have hb (t : ℝ) : ‖loss i r (evolve A t V)‖ ≤ 2 * ‖V‖ := by
    exact (loss_le _ _ _).trans_eq (by rw [evolve_norm ha])
  have hh (t : ℝ) (ht : |t| ≤ ((r:ℝ)+1)/front v) :
      ‖loss i r (evolve A t V)‖ ≤ early p r ‖V‖ := by
    apply (light_window ha hv hV hs ht).trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (damp p (by positivity : 0 < (r:ℝ)+1))
        (by positivity : 0 ≤ 2*‖V‖)) bill_nonneg).trans_eq
    unfold early; ring
  have he := from_window (early_nn p r (norm_nonneg V)) (by positivity)
    (by positivity : 0 < ((r:ℝ)+1)/front v) hb hh p t
  rwa [div_pow,div_div_eq_mul_div] at he

end Propagation
end Kitaev
