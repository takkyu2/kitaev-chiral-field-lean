module

public import Chiral.SeedFirst
public import Chiral.Drive

/-!
# Exact reindexing with the original spatial drive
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

theorem arms_decompose (p : Cell L) :
    (∑ a, ∑ b, Kitaev.pair (bond L p a) b) =
      (∑ a, Kitaev.pair (bond L p a) a) + otherArms (p,false) := by
  unfold otherArms
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : Kitaev.pair (bond L p a) a =
      ∑ b, if a = b then Kitaev.pair (bond L p a) b else 0 := by simp
  rw [he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split <;> simp; rfl

theorem linear_center (J : ℝ) (h : Triple) (p : Cell L) :
    Propagation.center (fun _ => J) J h 0 p =
      J • otherArms (p,false) + ∑ a, (-h a) • (σ (p,false) a + σ (p,true) a) := by
  rw [Propagation.center,arms_decompose]
  simp only [Complex.coe_smul,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,Fintype.sum_bool,
    smul_add,Finset.sum_add_distrib,Finset.smul_sum,neg_smul,Finset.sum_neg_distrib]
  abel

theorem seed_total (s : Cell L → ℝ) (a : Axis) :
    (∑ p, seed s p (some a)) =
      ∑ p, s p • (σ (p,false) a + σ (p,true) a) := by
  have ht := Equiv.sum_comp (Equiv.addRight (offset L a)) (fun r => s r • σ (r,true) a)
  simp only [seed,smul_add,Finset.sum_add_distrib,Equiv.coe_addRight] at *
  rw [ht]

theorem first_center (s : Cell L → ℝ) (J : ℝ) (h : Triple) :
    (∑ p, s p • Propagation.center (fun _ => J) J h 0 p) = firstSum s J h := by
  simp only [firstSum,linearAt,Fintype.sum_option,coeff,linear_center,smul_add _ (J • otherArms _) _,
    Finset.sum_add_distrib,Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [seed,smul_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.smul_sum,seed_total,Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

end PlaneSpin
end Kitaev
