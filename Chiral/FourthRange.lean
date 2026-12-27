module

public import Chiral.CouplingOrder

/-!
# Volume-uniform local order of the exact spin conjugation through its remainder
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

variable {U D : Obs L} {d u : ℕ → ℝ}

def secondCost (f d u : ℕ → ℝ) (p : ℕ) :=
  |(1/2:ℝ)| * commuteCost (f+d) u p

def thirdCost (f d u : ℕ → ℝ) (p : ℕ) :=
  |(1/6:ℝ)| * commuteCost (commuteCost (f+f+d) u) u p

def tripleCost (f u : ℕ → ℝ) :=
  commuteCost (commuteCost (commuteCost f u) u) u

def fourthCost (f d u : ℕ → ℝ) :=
  duration u (tripleCost (d+f) u) + duration u (tripleCost f u)

theorem orders (hV : Order V f b 1) (hD : Order D d b 1)
    (hU : Order U u b 1) (hr : Rapid U u) (hu : star U = -U)
    (he : V + bracket A U = D) :
    Order (y₂ V D U) (secondCost f d u) b 2 ∧
    Order (y₃ V D U) (thirdCost f d u) b 3 ∧
    Order (fourth A V U) (fourthCost f d u) b 4 := by
  have hh : bracket A U = D-V := by rw [← he]; abel
  have hx : Order (bracket A U) (d+f) b 1 := hh.symm ▸ hD.sub hV
  have ha : Order (b₄ A U) (tripleCost (d+f) u) b 4 :=
    ((hx.comm hU).comm hU).comm hU
  have hv : Order (b₃ V U) (tripleCost f u) b 4 :=
    ((hV.comm hU).comm hU).comm hU
  exact ⟨((hV.add hD).comm hU).scale _,((((hV.add hV).add hD).comm hU).comm hU).scale _,
    (ha.tail hu hr 3).add (hv.tail hu hr 2)⟩

theorem full_orders (ha : A.IsHermitian) (hv : Speed A 1 v) (ht : Diagonalizes A F)
    (hg : 0 < g) (h : Layer V s b) (hV : V.IsHermitian) (hb : b ≤ 1) :
    let D := channel A F g V
    let U := generator A F g V
    let f := localCost s
    let d := filtered v g s 0
    let u := filtered v g s 1
    (flow U 1 (A+V) = A + D + y₂ V D U + y₃ V D U + fourth A V U) ∧
    Order D d b 1 ∧ Order U u b 1 ∧
    Order (y₂ V D U) (secondCost f d u) b 2 ∧
    Order (y₃ V D U) (thirdCost f d u) b 3 ∧
    Order (fourth A V U) (fourthCost f d u) b 4 := by
  obtain ⟨hd,hu,hr⟩ := h.first_filters ha hv ht hg hb
  have he := commutator_equation ha ht g V
  exact ⟨expand_exact he,hd,hu,orders h.first hd hu hr (generator_skew _ _ _ hV) he⟩

open Coupled
def spinVelocity (x y κ : ℝ) := velocity (exchange x y) 0 0 κ

def spinFourth (x y κ g : ℝ) := fourthCost (localCost 1)
  (filtered (spinVelocity x y κ) g 1 0) (filtered (spinVelocity x y κ) g 1 1)

theorem spin_fourth (hL : 2 ≤ L) {x y κ J : ℝ} {h : Triple}
    (ht : Diagonalizes (exactH L x y κ) F) (hg : 0 < g) (hb : perturbStrength J h ≤ 1) :
    let A := exactH L x y κ
    let V := perturb L J h
    let U := generator A F g V
    Order (fourth A V U) (spinFourth x y κ g) (perturbStrength J h) 4 ∧
    ‖fourth A V U‖ ≤ (L:ℝ)^2 * (spinFourth x y κ g 0 * perturbStrength J h ^ 4) := by
  have hh := (full_orders (spinH_hermitian hL (exchange x y) 0 0 κ) (spin_speed _ _ _ _)
    ht hg (perturb_layer L J h) (perturb_herm hL J h) hb).2.2.2.2.2
  exact ⟨hh,hh.norm⟩

end Propagation
end Kitaev
