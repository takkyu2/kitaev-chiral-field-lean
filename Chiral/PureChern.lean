module

public import Chiral.FieldChern

/-!
# The coupled weak-field phase for every direction off the coordinate planes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}
variable {Q : Input}
variable {C F : ℝ} {s : Cell L → ℝ}
open FinalStep
variable {η β t : ℝ} {v₀ : Triple}
open Effective

theorem Pure.chiral (h : Pure Q β C) (hβ : 0 < β)
    (hc : ChiralPhase Q Q.z) : ChiralPhase Q (Coupled.product Q.h) := by
  obtain ⟨x,y,m,B,hm,_,hr⟩ := hc
  have hs : 0 < m * Coupled.product Q.h := by
    rcases mul_pos_iff.mp hm with ha|ha
    · exact mul_pos ha.1 (h.sign_match.mp ha.2)
    have hn : Coupled.product Q.h ≤ 0 := not_lt.mp (fun hh => ha.2.not_gt (h.sign_match.mpr hh))
    exact mul_pos_of_neg_of_neg ha.1 (lt_of_le_of_ne hn (h.nonzero hβ))
  exact ⟨x,y,m,B,hs,line_of_mass hr.2.1 hr.2.2.1 hs,hr⟩

def Magnetic (Q : Input) (e : ℝ) : Prop :=
  SpinPhase Q e ∧ Q.M = 4*nodeFactor Q.axes*cubic Q.axes * |Coupled.product Q.h| / Q.energy^2 ∧
  Coupled.product Q.h ≠ 0 ∧ ChiralPhase Q (Coupled.product Q.h)

theorem magnetic (hC : 0 ≤ C) (hβ : 0 < β) (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input, Pure Q β C → Q.amp < δ →
      Magnetic Q (A*Q.amp^(1-η)) := by
  obtain ⟨A,δ,ha,hd,hs⟩ := pure_reduction (P := fun Q => ChiralPhase Q Q.z)
    hC hβ hη hη' (fun _ ht he => with_chern (pureFloor_pos hβ hC) (le_refl 3) ht he)
  refine ⟨A,δ,ha,hd,?_⟩
  intro Q h hq
  obtain ⟨h₁,h₂⟩ := hs Q h hq
  exact ⟨h₁,h.mass_eq,h.nonzero hβ,h.chiral hβ h₂⟩

theorem any_direction (hC : 0 ≤ C) (hv : Coupled.product v₀ ≠ 0) (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Around Q.axes → Q.κ = 0 → ∀ t : ℝ, t ≠ 0 → Q.h = t • v₀ →
    |Q.J| ≤ C * Q.energy * Q.amp → Q.amp < δ → Magnetic Q (A*Q.amp^(1-η)) := by
  obtain ⟨A,δ,ha,hd,hs⟩ := magnetic hC (inclination_pos hv) hη hη'
  exact ⟨A,δ,ha,hd,fun Q hk hx hκ _ ht hh hj =>
    hs Q (Pure.of_direction hk hx hκ hv ht hh hj)⟩

end WeakSpin
end Kitaev
