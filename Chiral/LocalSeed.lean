module

public import Chiral.PolarGrade
public import Chiral.PolarLinear
public import Chiral.SpinLayer

/-!
# The four types of insertions with the actual varying cell weights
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

/-- The off-colour exchange centred at a site. -/
def otherArms (i : Site L) : Obs L :=
  ∑ a : Axis, ∑ b : Axis, if a = b then 0 else Kitaev.pair (i,nbr i a) b

def unitSeed (i : Site L) : Kind → Obs L
  | none => otherArms i
  | some a => Coupled.ends i a

/-- A magnetic insertion is grouped by edges. Its two ends use different times. -/
def seed (s : Cell L → ℝ) (p : Cell L) : Kind → Obs L
  | none => s p • otherArms (p,false)
  | some a => s p • σ (p,false) a + s (p+offset L a) • σ (p+offset L a,true) a

def linearAt (s : Cell L → ℝ) (J : ℝ) (h : Triple) (p : Cell L) : Obs L :=
  ∑ k : Kind, coeff J h k • seed s p k

theorem seed_one (p : Cell L) (k : Kind) : seed 1 p k = unitSeed (p,false) k := by
  cases k <;> simp only [seed,Pi.one_apply,one_smul] <;> rfl

theorem unit_total (k : Kind) : (∑ p : Cell L, unitSeed (p,false) k) = vertex L k := by
  cases k with
  | none => rfl
  | some a => exact (edge_sum a).symm

theorem unit_grade (hl : Even L) (p : Cell L) (k : Kind) (a : Axis) :
    Cross (unitSeed (p,false) k) (Kitaev.mask (linearMask hl a)) (grade a k) := by
  cases k with
  | some b => exact graded_add (field_cross hl _ b a) (field_cross hl _ b a)
  | none =>
    apply cross_zero.mpr
    unfold unitSeed otherArms
    refine Commute.sum_left _ _ _ fun b _ => Commute.sum_left _ _ _ fun c _ => ?_
    split
    · exact Commute.zero_left _
    exact Response.pair_mask hl p b c a

theorem seed_mask_charge {ν : Cell L → Bit} (hm : ∀ r, rad p r ≤ 2 → μ r = ν r)
    (hi : rad p i.1 ≤ 1) (a : Axis) : charge μ i a = charge ν i a := by
  have ht (r : Cell L) (hr : r = (endpoints L i.2 a).1 ∨ r = (endpoints L i.2 a).2) :
      μ (i.1-r) = ν (i.1-r) := by
    have hc := endpoint_range _ _ _ hr
    apply hm
    refine (rad_triangle p i.1 _).trans (add_le_add hi (show rad i.1 (i.1-r) ≤ 1 from ?_))
    exact max_le (near_coord hc.1 (Or.inl rfl : (0 : ZMod L) = 0 ∨ (0 : ZMod L) = 1)
      (by simp)) (near_coord hc.2 (Or.inl rfl : (0 : ZMod L) = 0 ∨ (0 : ZMod L) = 1)
      (by simp))
  rw [charge,charge,ht _ (Or.inl rfl),ht _ (Or.inr rfl)]

theorem seed_mask_spin {ν : Cell L → Bit} (hm : ∀ r, rad p r ≤ 2 → μ r = ν r)
    (hi : rad p i.1 ≤ 1) (a : Axis) :
    Cross (σ i a) (Kitaev.mask μ) (charge ν i a) := by
  rw [← seed_mask_charge hm hi]
  exact spin_mask _ _ _

def detector (hl : Even L) : Kind → Cell L → Bit
  | none => quadMask hl
  | some a => linearMask hl (a+1)

theorem seed_detect (hl : Even L) (k : Kind)
    (hm : ∀ r, rad p r ≤ 2 → μ r = detector hl k r) :
    Cross (seed s p k) (Kitaev.mask μ) 1 := by
  cases k with
  | none =>
    apply graded_real
    refine cross_sum_left fun a => cross_sum_left fun b => ?_
    split
    · simp
    next hab =>
      have he : charge (detector hl none) (p,false) b +
          charge (detector hl none) (p+offset L a,true) b = 1 := by
        rw [detector,quad_charge,ite_eq_right hab]
      rw [← he]
      exact (seed_mask_spin hm (i := (p,false)) (by simp) b).mul_left
        (seed_mask_spin hm (i := (p+offset L a,true)) (offset_rad p a) b)
  | some a =>
    have ht (i : Site L) (hi : rad p i.1 ≤ 1) : Cross (σ i a) (Kitaev.mask μ) 1 := by
      have hh := seed_mask_spin hm hi a
      rwa [detector,linear_charge,ite_eq_right (show a ≠ a+1 by fin_cases a <;> decide)] at hh
    exact graded_add (graded_real (ht (p,false) (by simp)) _)
      (graded_real (ht (p+offset L a,true) (offset_rad p a)) _)

theorem seed_quiet (k : Kind) (hm : ∀ r, rad p r ≤ 2 → μ r = 0) :
    Cross (seed s p k) (Kitaev.mask μ) 0 := by
  have ht (i : Site L) (hi : rad p i.1 ≤ 1) (a : Axis) : Cross (σ i a) (Kitaev.mask μ) 0 := by
    simpa [charge] using (seed_mask_spin (ν := 0) hm hi a)
  cases k with
  | none =>
    apply graded_real
    refine cross_sum_left fun a => cross_sum_left fun b => ?_
    split
    · simp
    have hh := (ht (p,false) (by simp) b).mul_left
      (ht (p+offset L a,true) (offset_rad p a) b)
    rw [zero_add] at hh
    exact hh
  | some a =>
    exact graded_add (graded_real (ht (p,false) (by simp) a) _)
      (graded_real (ht (p+offset L a,true) (offset_rad p a) a) _)

end PlaneSpin
end Kitaev
