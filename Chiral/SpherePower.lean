module

public import Chiral.PowerWeight

/-!
# The four powers consumed passing from site bounds to ball tails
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

variable {f g₁ : ℕ → ℝ} {a c : ℝ}

def invSphere (n : ℕ) := 16 * (1 / ((n:ℝ)+1)^2)
def powerBill := ∑' n, invSphere n

theorem invSphere_sum : Summable invSphere := by
  have he := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).comp_injective
    Nat.succ_injective
  apply (he.mul_left 16).congr
  intro n
  simp only [invSphere,Function.comp_apply,Nat.cast_succ]

theorem powerBill_nn : 0 ≤ powerBill := tsum_nonneg fun n => by unfold invSphere; positivity

theorem sphere_power (p : Cell L) (T : Finset (Index (Site L))) :
    ∑ j ∈ T, 1 / ((rad p j.1.1:ℝ)+1)^4 ≤ powerBill := by
  let d (j : Index (Site L)) := rad p j.1.1
  let k (n : ℕ) := 1 / ((n:ℝ)+1)^4
  have hh (j) (hj : j ∈ T) : d j ∈ T.image d := Finset.mem_image_of_mem d hj
  rw [← Finset.sum_fiberwise_of_maps_to' hh k]
  apply le_trans _ (invSphere_sum.sum_le_tsum (T.image d) (fun n _ => by unfold invSphere; positivity))
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (T.filter (fun j => d j = n)) ⊆ region p n :=
    fun j hj => region_mem.mpr (Finset.mem_filter.mp hj).2.le
  have hb := (Finset.card_le_card hc).trans (region_card p n)
  unfold invSphere k
  apply (mul_le_mul_of_nonneg_right
    (show (↑(T.filter (fun j => d j = n)).card:ℝ) ≤ 16*((n:ℝ)+1)^2 by exact_mod_cast hb)
    (by positivity : 0 ≤ (1:ℝ) / ((n:ℝ)+1)^4)).trans_eq
  have ht : 0 < (n:ℝ)+1 := by positivity
  field_simp

theorem loss_power (i : Site L) (p : ℕ) (ha : 0 ≤ a)
    (hh : ∀ j, power i (p+4) j * ‖bracket (gen j) V‖ ≤ a) (r : ℕ) :
    ‖loss i r V‖ * ((r:ℝ)+1)^p ≤ a * powerBill := by
  apply (mul_le_mul_of_nonneg_right (loss_bracket i r V) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (sphere_power i.1 (region i.1 r)ᶜ) ha)
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mem_compl,region_mem] at hj
  have he : (r:ℝ)+1 ≤ rad i.1 j.1.1 + (1:ℝ) := by
    exact_mod_cast Nat.add_le_add_right (lt_of_not_ge hj).le 1
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he p)
    (norm_nonneg _)).trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ) < ((rad i.1 j.1.1:ℝ)+1)^4),
    mul_assoc,← pow_add,mul_comm]
  exact hh j

def shortCost (f : ℕ → ℝ) (p : ℕ) := 1 + 2 * exp (speedCost f (p+4)) * powerBill

theorem shortCost_one (f : ℕ → ℝ) (p : ℕ) : 1 ≤ shortCost f p :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) powerBill_nn)

theorem Rapid.short (ha : A.IsHermitian) (h : Rapid A f) (hV : Piece i s V b)
    {t : ℝ} (ht : |t| ≤ 1) :
    Profile i (evolve A t V) (fun p => shortCost f p * b * ((s:ℝ)+1)^(p+4)) := by
  intro p
  have hb := hV.nonneg
  constructor
  · rw [evolve_norm ha]
    exact (hV.size.trans (le_mul_of_one_le_left hb (shortCost_one _ _))).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (shortCost_one _ _)) hb)
        (one_le_pow₀ (by simp)))
  intro r
  apply (loss_power i p (by positivity) (h.cone ha hV.loc ht _) r).trans
  have hh := mul_le_mul_of_nonneg_left hV.size
    (mul_nonneg (by positivity : 0 ≤ 2 * ((s:ℝ)+1)^(p+4) * exp (speedCost f (p+4))) powerBill_nn)
  unfold shortCost
  linarith only [hh,show 0 ≤ b * ((s:ℝ)+1)^(p+4) by positivity]

end Propagation
end Kitaev
