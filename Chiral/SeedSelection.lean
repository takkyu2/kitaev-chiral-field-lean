module

public import Chiral.IsolateSeed
public import Chiral.StarPinned

/-!
# Flux selection at a fixed anchor including exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

variable {α β γ : Kind} {o : Cell L}

/-- The neighbouring sum has fixed range even for the exchange vertices. -/
def bunch (p : Cell L) (α : Kind) := nearby (fun q => unitSeed (q,false) α) p

theorem bunch_two (hl : Even L) (p : Cell L) (α β : Kind) :
    flat L * bicom x y w (unitSeed (p,false) α) (bunch p β) * flat L =
      flat L * bicom x y w (unitSeed (p,false) α) (vertex L β) * flat L := by
  rw [← unit_total β]
  symm
  refine restrict_two _ _ fun q hd => ?_
  simp only [← seed_one,distant_two hl hd]

theorem bunch_three (hl : Even L) (p : Cell L) (α β γ : Kind) :
    flat L * tricom x y w (unitSeed (p,false) α) (bunch p β) (bunch p γ) * flat L =
      flat L * tricom x y w (unitSeed (p,false) α) (vertex L β) (vertex L γ) * flat L := by
  rw [← unit_total β,← unit_total γ]
  symm
  refine restrict_three _ _ _ fun q o hd => ?_
  simp only [← seed_one,distant_three hl hd]

theorem pick_two (hl : Even L) (hne : α ≠ β) (p : Cell L) :
    flat L * bicom x y w (unitSeed (p,false) α) (bunch p β) * flat L = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, grade a α + grade a β = 1 :=
    (by decide : ∀ i j : Kind, i ≠ j → ∃ a, grade a i + grade a j = 1) α β hne
  rw [bunch_two hl]
  exact vanish_two (unit_grade hl p α a) (kind_cross hl β a) ha _ _ _

theorem pick_three (hl : Even L) (hne : allowed α β γ = false) (p : Cell L) :
    flat L * tricom x y w (unitSeed (p,false) α) (bunch p β) (bunch p γ) * flat L = 0 := by
  rw [bunch_three hl]
  have ht : ∀ i j k : Kind, allowed i j k = false → (i = none ∧ j = none ∧ k = none) ∨
      ∃ a, grade a i + grade a j + grade a k = 1 := by decide
  rcases ht α β γ hne with ⟨rfl,rfl,rfl⟩|⟨a,ha⟩
  · rw [← seed_one]
    exact vanish_three (seed_detect hl none (μ := quadMask hl) (fun _ _ => rfl))
      (wrong_charged hl) (wrong_charged hl) (by decide) _ _ _
  exact vanish_three (unit_grade hl p α a) (kind_cross hl β a) (kind_cross hl γ a) ha _ _ _

theorem six_pinned (hl : Even L) (hL : 2 < L) (p : Cell L) :
    six (fun a b c => flat L * tricom x y w (unitSeed (p,false) a)
      (bunch p b) (bunch p c) * flat L) = -(flat L * starAtEdge x y w p * flat L) := by
  have he (a b c : Axis) :
      (if distinct a b c then flat L * tricom x y w (unitSeed (p,false) a)
          (bunch p b) (bunch p c) * flat L else 0) =
      flat L * (if distinct a b c then starOrder x y w a b c (p,false) else 0) * flat L +
      flat L * (if distinct a b c then starOrder x y w a b c (p+offset L a,true)
        else 0) * flat L := by
    split
    next hd =>
      rw [bunch_three hl,← add_mul,← mul_add]
      exact pin_star hL hd _
    simp
  simp only [six,he,starAtEdge,starSlice,responseStar,mul_add,add_mul,mul_neg,neg_mul,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    neg_add,neg_neg,starOrder]

end PlaneSpin
end Kitaev
