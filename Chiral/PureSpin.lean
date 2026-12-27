module

public import Chiral.PureDirection
public import Chiral.SpinPhase

/-!
# Physical pure-field rate, uniform on directions separated from the coordinate planes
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

theorem pure_reduction (hC : 0 ≤ C) (_hβ : 0 < β) (hη : 0 < η) (hη' : η < 1)
    {P : Input → Prop}
    (hh : ∀ τ : ℝ, 0 < τ → τ < 4/3-1 →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
      ∀ Q : Input, 0 < Q.energy → Around Q.axes → Q.q ≤ q →
        pureFloor β C*q^((3:ℝ)) ≤ |Q.z| → SpinPhase Q (A * |Q.z| ^ τ) ∧ P Q) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input, Pure Q β C → Q.amp < δ →
      SpinPhase Q (A*Q.amp^(1-η)) ∧ P Q := by
  let τ := (1-η)/3
  have ht : 0 < τ := by unfold τ; linarith
  obtain ⟨A,δ,hA,hδ,hs⟩ := hh τ ht (by unfold τ; linarith)
  have hc := pureScale_pos hC
  refine ⟨_,min δ (1/100)/pureScale C,mul_pos hA (powerFactor_pos hC τ),
    div_pos (lt_min hδ (by norm_num)) hc,?_⟩
  intro Q h hq
  rw [lt_div_iff₀ hc,mul_comm,lt_min_iff] at hq
  obtain ⟨hp,hP⟩ := hs _ (mul_pos hc h.amp) hq.1 Q h.pos h.near (h.bound hC) (h.z_floor hC)
  refine ⟨hp.increase ?_,hP⟩
  rw [mul_assoc,← show 3*τ = 1-η by unfold τ; ring]
  exact mul_le_mul_of_nonneg_left (h.power hC ht hq.2.le) hA.le

theorem pure_spin (hC : 0 ≤ C) (hβ : 0 < β) (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input, Pure Q β C → Q.amp < δ →
      SpinPhase Q (A*Q.amp^(1-η)) ∧
      Q.M = 4*nodeFactor Q.axes*cubic Q.axes * |Coupled.product Q.h| / Q.energy^2 ∧
      Coupled.product Q.h ≠ 0 := by
  have hh : ∀ τ : ℝ, 0 < τ → τ < 4/3-1 →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
      ∀ Q : Input, 0 < Q.energy → Around Q.axes → Q.q ≤ q →
        pureFloor β C*q^((3:ℝ)) ≤ |Q.z| → SpinPhase Q (A * |Q.z| ^ τ) ∧ True := by
    intro τ ht he
    obtain ⟨A,δ,ha,hd,hs⟩ := spin_phase (pureFloor_pos hβ hC) (le_refl 3) ht he
    exact ⟨A,δ,ha,hd,fun q hq hq' Q hk hx hu hz => ⟨(hs q hq hq' Q hk hx hu hz).1,trivial⟩⟩
  obtain ⟨A,δ,ha,hd,hs⟩ := pure_reduction (P := fun _ => True) hC hβ hη hη' hh
  exact ⟨A,δ,ha,hd,fun Q h hq => ⟨(hs Q h hq).1,h.mass_eq,h.nonzero hβ⟩⟩

end WeakSpin
end Kitaev
