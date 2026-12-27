module

public import Chiral.ConeColumns

/-!
# Exact separation on one sublattice and in one cone
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

def pocket (k : Gauge L) (x y κ t x₀ y₀ : ℝ) (p : Cell L) (s : ℕ) (a b : Bool) : Op (Pin L) :=
  of fun i j => if (hot k x y κ t i ∧ label k x₀ y₀ i = a ∧ color i = b) ∧
        (j ∈ pins p s ∧ color j = b) then star (orbital k (Patch.cell j) (Patch.cell i)) else 0

def mainCost (s : ℕ) (t : ℝ) := 3000000*t*(3*((s:ℝ)+1))
def variation (s : ℕ) (t ε : ℝ) := ((2*s:ℕ):ℝ)*(20*(8*t+ε))

theorem one_pocket (hx : Near x) (hy : Near y) (hx₀ : Near x₀) (hy₀ : Near y₀)
    (he : |x₀-x|+|y₀-y| ≤ ε) (ht : 0 < t) (hu : t ≤ 1) (hL : 1 ≤ L*t)
    (hs : variation s t ε ≤ 1/2) (k : Gauge L) (κ : ℝ) (p : Cell L) (a b : Bool) :
    Packed (WaveTest k x₀ y₀ p s) (pocket k x y κ t x₀ y₀ p s a b)
      (mainCost s t) (6*variation s t ε*mainCost s t) := by
  let z (i : Pin L) := if hot k x y κ t i ∧ label k x₀ y₀ i = a then
    modulation (px k i) (apex x₀ y₀ a).1 else 0
  let w (i : Pin L) := if hot k x y κ t i ∧ label k x₀ y₀ i = a then
    modulation (py k i) (apex x₀ y₀ a).2 else 0
  have hε : 0 ≤ ε := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans he
  have hm := apex_spec hx₀ hy₀ a
  have hz (i) : ‖z i‖ ≤ 20*(8*t+ε) := by
    unfold z
    split
    next h => rw [mod_norm _ hm.1]; exact (label_bound hx₀ hy₀ he h.1 h.2).1
    rw [norm_zero]; positivity
  have hw (i) : ‖w i‖ ≤ 20*(8*t+ε) := by
    unfold w
    split
    next h => rw [mod_norm _ hm.2.1]; exact (label_bound hx₀ hy₀ he h.1 h.2).2
    rw [norm_zero]; positivity
  let v := wavePin k x₀ y₀ p s a b
  let u := packet k x y κ t x₀ y₀ a b (start p s)
  have hh : pocket k x y κ t x₀ y₀ p s a b =
      vary w (extent p s true) (vary z (extent p s false) (rankTerm u v)) := by
    ext i j
    simp only [pocket,vary,rankTerm,of_apply,u,v,packet,wavePin]
    by_cases hi : hot k x y κ t i ∧ label k x₀ y₀ i = a ∧ color i = b
    · by_cases hj : j ∈ pins p s ∧ color j = b
      · rw [ite_eq_left ⟨hi,hj⟩,ite_eq_left hi,ite_eq_left hj,(extent_eq hj.1).1,(extent_eq hj.1).2]
        simp only [z,w,ite_eq_left (show hot k x y κ t i ∧ label k x₀ y₀ i = a from ⟨hi.1,hi.2.1⟩)]
        exact mod_split k p (Patch.cell j) (Patch.cell i) s hm.1 hm.2.1
      rw [ite_eq_right (fun h => hj h.2),ite_eq_right hj,mul_zero,zero_mul,zero_mul]
    rw [ite_eq_right (fun h => hi h.1),ite_eq_right hi,zero_mul,zero_mul,zero_mul]
  rw [hh]
  exact Packed.plane ⟨a,b,rfl⟩ (packet_norm hx hy ht hu hL k κ x₀ y₀ a b _)
    (wave_pin_norm hx₀ hy₀ k p s a b) (extent_le _ _ _) (extent_le _ _ _) (by positivity) hz hw hs

end Soft
end Kitaev
