module

public import Chiral.SilentCut
public import Chiral.SilentSpread

/-!
# The extension commutes with the entire star and with the severed Hamiltonian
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

open Coupled

theorem fan_link (h : ∀ a, Commute X (arm i a)) (a : Axis) :
    Commute (fan i X) (arm i a) := by
  apply fan_comm (h _)
  intro b
  by_cases hb : a = b
  · subst b
    rw [pull,arm,← mul_assoc,σ_sq,one_mul,(σ_commute (nbr_ne _ _) _ _).eq]
    exact h _
  rw [pull,mul_assoc,arm_flip _ hb,mul_neg,← mul_assoc,σ_sq,one_mul]
  exact (h _).neg_right

theorem fan_ends (h : ∀ a, Commute X (arm i a)) (a : Axis) :
    Commute (fan i X) (Coupled.ends i a) := by
  rw [ends_right]
  exact (fan_spin _ _ _).mul_right ((Commute.one_right _).add_right (fan_link h _))

theorem fan_severed (h : ∀ a, Commute X (arm i a)) (hh : Commute X (severed j))
    (hn : j ≠ i) (hr : ∀ a, j ≠ nbr i a) :
    Commute (fan i X) (severed j) := by
  apply fan_comm hh
  intro a
  have he : Commute (loose j) (σ i a) := by
    apply Commute.sum_left
    intro b _
    have ht : nbr j b ≠ i := fun he => hr b (by rw [← he,neighbor_neighbor])
    exact (σ_commute hn _ _).mul_left (σ_commute ht _ _)
  have hs : pull (severed j) i a = severed j+defect (exchange 1 1) i a := by
    have hi := pull_static i a (exchange 1 1) 0
    rw [zero_smul,sub_zero] at hi
    rw [severed,pull,mul_add,add_mul,← pull,exactH,hi,← he.eq,mul_assoc,σ_sq,mul_one,add_right_comm]
  rw [hs]
  apply hh.add_right
  apply Commute.sum_right
  intro b _
  split
  · exact Commute.zero_right _
  exact (h _).smul_right _

structure Guard (g : Gauge L) (f : Site L → ℝ) (i j : Site L) : Prop where
  size : 2 ≤ L
  even : Even L
  flat : nflux g = 0
  per : periodic g
  center : Silent i f
  outer : Silent j f
  ne : j ≠ i
  out : ∀ a, j ≠ nbr i a

def watcher (g : Gauge L) (f : Site L → ℝ) (i j : Site L) :=
  fan i (Wick.pivot g f j * sector g)

namespace Guard
variable (h : Guard g f i j)
include h

theorem links (a : Axis) : Commute (Wick.pivot g f j * sector g) (arm i a) :=
  on_sector (arms_same h.even h.flat h.per i a) (arm_reflect _ _).herm (arrow_sector h.outer g)
    (arrow_away h.per h.center h.outer h.ne h.out a)

theorem spin (a : Axis) : Commute (Coupled.ends i a) (watcher g f i j) :=
  (fan_ends h.links _).symm

theorem energy : Commute (watcher g f i j) (severed j) :=
  fan_severed h.links (severed_comm h.size h.even h.flat h.per h.outer) h.ne h.out

theorem filtered (hd : Diagonalizes (severed j) D) (a : Axis) (F : ℝ → ℝ) :
    Commute (act (severed j) D F (Coupled.ends i a)) (watcher g f i j) :=
  cross_zero.mp (act_cross (severed_herm j) hd h.energy (cross_zero.mpr (h.spin a)) F)

theorem compressed (hc : Commute X (watcher g f i j)) :
    Commute (Wick.pivot g f j) (compressAt g X) := by
  have hs := arrow_sector h.outer g
  obtain ⟨ha,hb⟩ := fan_side h.size h.even h.flat i hs
  have ht := congrArg (fun A => sector g*A*sector g) hc.eq
  change _ * _ = _ * _
  unfold watcher at ht
  simp only [← mul_assoc] at ht
  rw [hb,mul_assoc _ (fan _ _) (sector g),ha,hs.eq] at ht
  rw [compressAt,← mul_assoc,← mul_assoc,hs.eq]
  simpa only [mul_assoc] using ht.symm

end Guard

end PlaneSpin
end Kitaev
