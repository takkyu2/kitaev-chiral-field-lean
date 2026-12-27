module

public import Chiral.TailPiece

/-!
# Propagation of whole interaction sums through the integral remainders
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

variable {U : Obs L}

theorem Rapid.sum {α : Type} (T : Finset α) (X : α → Obs L) (k : α → ℕ → ℝ)
    (h : ∀ j ∈ T, Rapid (X j) (k j)) :
    Rapid (∑ j ∈ T, X j) (fun p => ∑ j ∈ T, k j p) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Unit,∅,fun _ => 0,fun _ => 0,fun _ => 0,by simp⟩
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi]
    apply ((h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono
    intro p
    rw [Finset.sum_insert hi]

def carried (k f : ℕ → ℝ) (d : ℕ) (p : ℕ) :=
  collect (fun q => k q * f (q+d)) p

theorem Rapid.carry (h : Rapid V f) (M : Obs L → Obs L) (k : ℕ → ℝ) (d : ℕ)
    (hk : ∀ p, 0 ≤ k p)
    (hs : ∀ {α : Type} (T : Finset α) (X : α → Obs L), M (∑ j ∈ T, X j) = ∑ j ∈ T, M (X j))
    (hh : ∀ {i s V b}, Piece i s V b →
      Profile i (M V) (fun p => k p * b * ((s:ℝ)+1)^(p+d))) :
    Rapid (M V) (carried k f d) := by
  obtain ⟨α,T,X,R,w,rfl,hl,hb⟩ := h
  let z (j : α) (p : ℕ) := k p * w j * ((R j:ℝ)+1)^(p+d)
  have hx (j) (hj : j ∈ T) : Rapid (M (X j)) (collect (z j)) := by
    obtain ⟨Y,he,hy⟩ := hl j hj
    rw [he,hs]
    exact profile_sum _ (fun q => hh (hy q))
  have hm (p) : ∑ j ∈ T, z j p ≤ k p * f (p+d) := by
    simpa only [z,Finset.mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (hb (p+d)) (hk p)
  rw [hs]
  apply (Rapid.sum T _ _ hx).mono
  intro p
  simp only [carried,collect,← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (hm p)
    (mul_le_mul_of_nonneg_left (hm _) (by norm_num))) (by positivity)

def duration (f g : ℕ → ℝ) := carried (shortCost f) g 4

theorem Rapid.around (hu : star U = -U) (h : Rapid U f) (hV : Rapid V g₁)
    {t : ℝ} (ht : |t| ≤ 1) : Rapid (flow U t V) (duration f g₁) :=
  hV.carry (flow U t) (shortCost f) 4 (fun p => zero_le_one.trans (shortCost_one f p))
    (fun T X => flow_sum U T X t) (fun hv => h.short_flow hu hv ht)

theorem Rapid.remainder (hu : star U = -U) (h : Rapid U f) (hV : Rapid V g₁)
    (n : ℕ) : Rapid (tail U V n) (duration f g₁) :=
  hV.carry (fun X => tail U X n) (shortCost f) 4 (fun p => zero_le_one.trans (shortCost_one f p))
    (fun T X => tail_sum U T X n) (fun hv => h.tail_piece hu hv n)

end Propagation
end Kitaev
