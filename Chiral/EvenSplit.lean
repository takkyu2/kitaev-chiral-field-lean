module

public import Chiral.EvenShape

/-!
# Complete decomposition of the cubic term at a fixed anchor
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

theorem three_shape (hl : Even L) (hL : 16 < L) (p : Cell L) :
    flat L * tricom x y cutEnergy (linearAt 1 J h p)
      (nearby (linearAt 1 J h) p) (nearby (linearAt 1 J h) p) * flat L =
      flat L * (layout (evenThree x y J h) L p +
        Coupled.product h • starAtEdge x y cutEnergy p) * flat L := by
  let G := fun α β γ => flat L * tricom x y cutEnergy (unitSeed (p,false) α)
    (bunch p β) (bunch p γ) * flat L
  let F := fun α β γ =>
    (coeff J h α * (coeff J h β * coeff J h γ)) • G α β γ
  have he (α : Kind) : spread α ⟨L,p,false⟩ = bunch p α := view_bunch hL p α
  have h₁ : (∑ α, ∑ β, ∑ γ, F α β γ) =
      (∑ α, ∑ β, ∑ γ, if allowed α β γ then F α β γ else 0) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => ?_
    split
    · rfl
    next hn => simp only [F,G,pick_three hl (Bool.eq_false_iff.mpr hn),smul_zero]
  have h₂ : six (fun a b c => F a b c) =
      -(Coupled.product h • six (fun a b c => G a b c)) := by
    simp only [six,Finset.smul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split
    next hd =>
      simp only [F,coeff,neg_mul,neg_neg,mul_neg,← mul_assoc,axes_product h hd,neg_smul]
    simp
  rw [nearby_one]
  have hn : linearAt (L := L) 1 J h p = ∑ α, coeff J h α • unitSeed (p,false) α := by
    simp only [linearAt,seed_one]
  rw [hn,tricom_sum1]
  simp only [tricom_sum2]
  simp only [tricom_sum3]
  simp only [tricom_real1]
  simp only [tricom_real2]
  simp only [tricom_real3,
    Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  change (∑ α, ∑ β, ∑ γ, F α β γ) = _
  rw [h₁,sum_allowed,h₂,show six (fun a b c => G a b c) =
    -(flat L * starAtEdge x y cutEnergy p * flat L) from
      six_pinned hl (by omega) p,smul_neg,neg_neg,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  simp only [layout,evenThree,mixedJet,Pi.add_apply,tripleJet,sprout,he,Finset.mul_sum,
    Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,smul_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [F,coeff,G]
  module

end PlaneSpin
end Kitaev
