module

public import Chiral.Eliminate

/-!
# Flux grading of the two and three insertions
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

abbrev Kind := Option Axis

def vertex (L : ℕ) [NeZero L] : Kind → Obs L
  | none => wrong L
  | some a => component L a

def coeff (J : ℝ) (h : Triple) : Kind → ℝ
  | none => J
  | some a => -h a

def grade (p : Axis) : Kind → Bit
  | none => 0
  | some a => if a = p then 0 else 1

theorem sum_kind (J : ℝ) (h : Triple) :
    perturb L J h = ∑ a : Kind, coeff J h a • vertex L a := by
  rw [Fintype.sum_option]
  simp only [perturb,mag,coeff,vertex,Complex.coe_smul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem kind_cross (hl : Even L) (a : Kind) (p : Axis) :
    Cross (vertex L a) (mask (linearMask hl p)) (grade p a) := by
  cases a with
  | some a => exact component_cross hl a p
  | none =>
    apply cross_zero.mpr
    unfold vertex wrong
    refine Commute.sum_left _ _ _ fun r _ => Commute.sum_left _ _ _ fun a _ =>
      Commute.sum_left _ _ _ fun b _ => ?_
    split
    · exact Commute.zero_left _
    exact Response.pair_mask hl r a b p

variable {U V W R : Obs L} {m : Cell L → Bit} {a b c : Bit}

theorem second_kill (hr : Commute R (mask m)) (hu : Cross U (mask m) a) (hv : Cross V (mask m) b)
    (he : a + b = 1) : second (flat L) R U V = 0 := by
  have ht := (hu.mul_left_comm hr).mul_left hv
  rw [he] at ht
  simpa only [second,← mul_assoc] using mask_kill ht

theorem cubic_kill (hr : Commute R (mask m)) (hu : Cross U (mask m) a) (hv : Cross V (mask m) b)
    (hw : Cross W (mask m) c) (he : a + b + c = 1) :
    cubic (flat L) R U V W = 0 := by
  have ht := (((hu.mul_left_comm hr).mul_left hv).mul_left_comm hr).mul_left hw
  rw [he] at ht
  simpa only [cubic,← mul_assoc] using mask_kill ht

theorem second_select (hl : Even L) (hr : ∀ s, Commute R (Kitaev.W (L := L) s))
    {u v : Kind} (hne : u ≠ v) :
    second (flat L) R (vertex L u) (vertex L v) = 0 := by
  obtain ⟨p,hp⟩ : ∃ p, grade p u + grade p v = 1 :=
    (by decide : ∀ a b : Kind, a ≠ b → ∃ p, grade p a + grade p b = 1) u v hne
  exact second_kill (mask_comm hr _) (kind_cross hl u p) (kind_cross hl v p) hp

def distinct (a b c : Axis) : Bool := decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)

def allowed : Kind → Kind → Kind → Bool
  | none, some b, some c => b == c
  | some a, none, some c => a == c
  | some a, some b, none => a == b
  | some a, some b, some c => distinct a b c
  | _, _, _ => false

theorem cubic_select (hl : Even L) (hr : ∀ s, Commute R (Kitaev.W (L := L) s))
    {u v w : Kind} (hne : allowed u v w = false) :
    cubic (flat L) R (vertex L u) (vertex L v) (vertex L w) = 0 := by
  have hx : ∀ u v w : Kind, allowed u v w = false → (u = none ∧ v = none ∧ w = none) ∨
      ∃ p, grade p u + grade p v + grade p w = 1 := by decide
  rcases hx u v w hne with ⟨rfl,rfl,rfl⟩|⟨p,hp⟩
  · exact cubic_kill (mask_comm hr _) (wrong_charged hl) (wrong_charged hl) (wrong_charged hl)
      (by decide)
  exact cubic_kill (mask_comm hr _) (kind_cross hl u p) (kind_cross hl v p) (kind_cross hl w p) hp

end Coupled
end Kitaev
