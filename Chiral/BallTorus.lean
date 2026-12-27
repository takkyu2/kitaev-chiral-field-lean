module

public import Chiral.BallSpin

/-!
# Uniform bounds over all ordered bases, band states and local spin operators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Frequency Thermal Propagation Paths WeakSpin Claim Filter Topology
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {i j : Site L} {r s : ℕ}
variable {A B R H : Obs L} {D : Frame (Space L)} {Q : Input}
variable {a F e M g u v w t z : ℝ}

/-- The rate is independent of the support radii, which can vary with the volume.
Only the first operator must lie in the local indistinguishability radius. -/
def OnTori (Q : Input) (M a F : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
  ∀ (D : Frame (Space L)) (R : Obs L), Diagonalizes (Q.H L) D → InBand D R →
  ∀ (i j : Site L) (r s : ℕ) (A B : Obs L), r ≤ L/32 → Local i r A → Local j s B →
    ‖covariance R A B‖ ≤ localCost Q M F r s *
      Real.exp (-(localRate Q M a * outside i j r s)) * ‖A‖ * ‖B‖

theorem tori (h : FiniteBand Q M e) :
    ∃ a F : ℝ, 0 < a ∧ 0 < F ∧ OnTori Q M a F := by
  obtain ⟨hM,a,F,ha,hF,hb⟩ := h
  refine ⟨a,F,ha,hF,?_⟩
  filter_upwards [hb] with L hL
  intro inst hl D R hf hr i j r s A B hw hi hj
  exact at_volume hM ha hF (hL hl).1 (hL hl).2 hf hr hi hj hw

theorem all_readings (h : OnTori Q M a F) :
    ∀ᶠ w in SpinLimit.readings Q,
    ∀ (i j : Site w.t.side) (r s : ℕ) (A B : Obs w.t.side), r ≤ w.t.side/32 →
    Local i r A → Local j s B →
    ‖covariance w.R A B‖ ≤ localCost Q M F r s *
      Real.exp (-(localRate Q M a * outside i j r s)) * ‖A‖ * ‖B‖ := by
  have hg : Tendsto (fun w : SpinLimit.Reading Q => w.t.side) (SpinLimit.readings Q) atTop :=
    tendsto_comap
  filter_upwards [hg.eventually h] with w hw
  exact hw w.even w.F w.R w.diag w.state

end Clustering
end Kitaev
