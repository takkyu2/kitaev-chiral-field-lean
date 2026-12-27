module

public import Chiral.ChargedCost

/-!
# Uniformly translated flux charges for all twelve local couplings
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

theorem charge_integral (m : Cell L → Bit) (i : Site L) (a : Axis) :
    ∑ p, m p * charge (δ p) i a = charge m i a := by
  simp [charge,δ,mul_add,Finset.sum_add_distrib]

omit [NeZero L] in
theorem charge_translation (r s p : Cell L) (u : Bool) (a : Axis) :
    charge (δ (r+p)) (r+s,u) a = charge (δ p) (s,u) a := by
  simp [charge,δ,add_sub_assoc]

def fieldFamily (L : ℕ) [NeZero L] (u : Bool) (a : Axis) (r : Cell L) : Obs L := σ (r,u) a
def pairFamily (L : ℕ) [NeZero L] (a b : Axis) (r : Cell L) := pair (bond L r a) b

theorem spin_charged (hl : Even L) (u : Bool) (a : Axis) :
    ChargedFamily (fieldFamily L u a) := by
  have hx : ∃ p : Cell L, charge (δ p) (0,u) a = 1 := by
    by_contra! hn
    have hz (p : Cell L) : charge (δ p) (0,u) a = 0 :=
      (by decide : ∀ z : Bit, z ≠ 1 → z = 0) _ (hn p)
    have he := charge_integral (linearMask hl (a+1)) (0,u) a
    simp only [hz,mul_zero,Finset.sum_const_zero,linear_charge,
      ite_eq_right (show a ≠ a+1 by fin_cases a <;> decide)] at he
    exact zero_ne_one he
  obtain ⟨p,hp⟩ := hx
  refine ⟨fun r => σ_reflection _ _,p,fun r => ?_⟩
  have he := charge_translation r 0 p u a
  rw [add_zero,hp] at he
  rw [← he]
  exact spin_face _ _ _

theorem pair_charged (hl : Even L) {a b : Axis} (hab : a ≠ b) :
    ChargedFamily (pairFamily L a b) := by
  have hx : ∃ p : Cell L, charge (δ p) (0,false) b + charge (δ p) (offset L a,true) b = 1 := by
    by_contra! hn
    have hz (p : Cell L) : charge (δ p) (0,false) b + charge (δ p) (offset L a,true) b = 0 :=
      (by decide : ∀ z : Bit, z ≠ 1 → z = 0) _ (hn p)
    have he := quad_charge hl 0 a b
    rw [zero_add,ite_eq_right hab,← charge_integral,← charge_integral _ (offset L a,true),
      ← Finset.sum_add_distrib] at he
    simp only [← mul_add,hz,mul_zero,Finset.sum_const_zero] at he
    exact zero_ne_one he
  obtain ⟨p,hp⟩ := hx
  refine ⟨fun r => (σ_reflection _ _).mul (σ_reflection _ _)
    (σ_commute (bond_ne L r a) _ _),p,fun r => ?_⟩
  have he := charge_translation r 0 p false b
  rw [add_zero] at he
  rw [← hp,← he,← charge_translation r (offset L a) p true b]
  exact (spin_face (r,false) b _).mul_left (spin_face (r+offset L a,true) b _)

end Coupled
end Kitaev
