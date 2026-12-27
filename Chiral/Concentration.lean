module

public import Chiral.Cone
public import Chiral.Geometric
public import Chiral.Moment

/-!
# Uniform quadratic suppression at the two Dirac nodes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Grid
open ZMod Real

variable {L : ℕ} [NeZero L]


open Bloch LocalMoment Polynomial

def weight (m : ℕ) (x y : ℝ) (z : ℂ) :=
  geometric m z (node x y) + geometric m z (star (node x y))

variable {x y t : ℝ} {m k : ℕ} {z w : ℂ}

theorem weight_nonneg (m : ℕ) (x y : ℝ) (z : ℂ) : 0 ≤ weight m x y z :=
  add_nonneg (geometric_nonneg _ _ _) (geometric_nonneg _ _ _)

theorem weight_sum (hx : Near x) (hy : Near y) (hm : m ≤ L) (hz : ‖z‖ = 1) :
    ∑ i : ZMod L, weight m x y (z*root i) ≤ 2*L*m := by
  unfold weight
  rw [Finset.sum_add_distrib,show (2:ℝ)*L*m = L*m + L*(m:ℝ) by ring]
  exact add_le_add (geometric_sum hm hz (norm_node hx hy))
    (geometric_sum hm hz (by rw [norm_star,norm_node hx hy]))

theorem weight_lower (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hm : 0 < m) (ht : ‖f x y z w‖^2 ≤ 256*t) :
    (m:ℝ)^2 ≤ 8 * weight m x y z * (1 + (m:ℝ)^2 * (25600*t)) := by
  have hh (a : ℂ) (ha : ‖a‖ = 1) (hb : geometric m z a ≤ weight m x y z)
      (hc : ‖z-a‖ ≤ 10 * ‖f x y z w‖) :
      (m:ℝ)^2 ≤ 8 * weight m x y z * (1 + (m:ℝ)^2 * (25600*t)) := by
    have hq : ‖z-a‖^2 ≤ 25600*t := by
      nlinarith only [ht,pow_le_pow_left₀ (norm_nonneg _) hc 2]
    have hn := weight_nonneg m x y z
    refine le_trans (geometric_lower hm hz ha) ?_
    gcongr
  rcases near_node hx hy hz hw with h|h
  · exact hh _ (norm_node hx hy) (le_add_of_nonneg_right (geometric_nonneg _ _ _)) h
  exact hh _ (by rw [norm_star,norm_node hx hy])
    (le_add_of_nonneg_left (geometric_nonneg _ _ _)) h

def diracCost : ℝ := 128 * (1+25600^2)

theorem peak_local {m : ℕ} (hm : m = 2^(k+1))
    (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (ht : ‖f x y z w‖^2 ≤ 256*t) (hu : t ≤ 1) :
    (m:ℝ)^4 * eval t (peak (k+1)) ≤ diracCost * (weight m x y z * weight m y x w) := by
  have h0 : 0 ≤ t := by linarith [sq_nonneg ‖f x y z w‖]
  have hpos : 0 < m := hm.symm ▸ pow_pos (by decide) _
  have ha := weight_lower hx hy hz hw hpos ht
  have hb := weight_lower hy hx hw hz hpos (t := t) (by rwa [f_flip])
  let G := weight m x y z * weight m y x w
  let u := (m:ℝ)^2 * t
  have hG : 0 ≤ G := mul_nonneg (weight_nonneg _ _ _ _) (weight_nonneg _ _ _ _)
  have hmul : (m:ℝ)^4 ≤ (64*G) * (1+25600*u)^2 := by
    have he := mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg _).trans ha)
    calc
      _ = (m:ℝ)^2 * (m:ℝ)^2 := by ring
      _ ≤ _ := he
      _ = _ := by unfold G u; ring
  obtain ⟨hn,h1,h2⟩ := peak_bounds h0 hu (k+1)
  have h' : u^2 * eval t (peak (k+1)) ≤ 1 := by
    unfold u
    rw [hm]
    push_cast
    exact h2
  have hf : (1+25600*u)^2 * eval t (peak (k+1)) ≤ 2*(1+25600^2) := by
    have hsq : (1+25600*u)^2 ≤ 2*(1+25600^2*u^2) := by
      nlinarith only [sq_nonneg (1-25600*u)]
    linarith only [mul_le_mul_of_nonneg_right hsq hn,h1,h']
  refine le_trans (mul_le_mul_of_nonneg_right hmul hn) ?_
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hf (by positivity)) (le_of_eq (by
    unfold G diracCost; ring))

theorem peak_grid {m : ℕ} (hm : m = 2^(k+1)) (hL : m ≤ L)
    (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {t : Cell L → ℝ} (ht : ∀ i, ‖f x y (z*root i.1) (w*root i.2)‖^2 ≤ 256*t i)
    (hu : ∀ i, t i ≤ 1) :
    (m:ℝ)^4 * ∑ i, eval (t i) (peak (k+1)) ≤ diracCost * (2*L*(m:ℝ))^2 := by
  have h (i : Cell L) := peak_local hm hx hy
    (z := z*root i.1) (w := w*root i.2) (by simp [hz]) (by simp [hw]) (ht i) (hu i)
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => h i) ?_
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  have h0 : 0 ≤ diracCost := by unfold diracCost; positivity
  apply mul_le_mul_of_nonneg_left _ h0
  rw [sq]
  exact mul_le_mul (weight_sum hx hy hL hz) (weight_sum hy hx hL hw)
    (Finset.sum_nonneg fun _ _ => weight_nonneg _ _ _ _) (by positivity)

/-- A pointwise spectral comparison. The comparison spectrum may be massive. -/
theorem local_bound {ι : Type} [Fintype ι] {v a : ι → ℝ} {t : Cell L → ℝ}
    (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (ht : ∀ i, ‖f x y (z*root i.1) (w*root i.2)‖^2 ≤ 256*t i)
    (hu : ∀ i, t i ≤ 1) (hv : ∀ i, 0 ≤ v i) (ha : ∀ i, 0 ≤ a i)
    (hL : 2^(k+1) ≤ L)
    (he : Matches v a t (fun _ => ((L:ℝ)^2)⁻¹) (2^(k+2))) :
    |absSum v a - absSum t (fun _ => ((L:ℝ)^2)⁻¹)| ≤ diracCost / ((2:ℝ)^k)^3 := by
  have ht' (i : Cell L) : 0 ≤ t i := by
    linarith only [ht i,sq_nonneg ‖f x y (z*root i.1) (w*root i.2)‖]
  refine le_trans (matches_sqrt he hv ht' ha (fun _ => by positivity)) ?_
  have hp := peak_grid rfl hL hx hy hz hw ht hu
  push_cast at hp
  rw [peakSum,← Finset.mul_sum]
  have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hpow : 0 < (2:ℝ)^k := by positivity
  rw [pow_succ (2:ℝ) k] at hp
  field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpow)
  linarith only [hp]

end Grid
end Kitaev
