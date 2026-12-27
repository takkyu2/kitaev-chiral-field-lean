module

public import Chiral.CappedPath

/-!
# Spin spectra and covariance along spatially stopped paths
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

open Continuation Effective Thermal Paths

variable {L : ℕ} [NeZero L] {Q : Input} {x y m σ M e : ℝ} {B : Triple}
variable {s : Cell L → ℝ}

/-- Cap each cell time at the prescribed profile. -/
def stopTime {L : ℕ} (s : Cell L → ℝ) (t : unitInterval) (p : Cell L) :=
  min (s p) (t:ℝ)

omit [NeZero L] in
theorem stop_slow (hs : Slow s) (t : unitInterval) : Slow (stopTime s t) :=
  hs.cap (uniform_slow L t.2)

omit [NeZero L] in
theorem stop_zero (hs : Slow s) : stopTime s 0 = 0 :=
  funext fun p => min_eq_right (hs.1 p).1

omit [NeZero L] in
theorem stop_one (hs : Slow s) : stopTime s 1 = s :=
  funext fun p => min_eq_left (hs.1 p).2

def profileRoad (Q : Input) (x y m : ℝ) (B : Triple) (s : Cell L → ℝ) (t : unitInterval) :=
  rampH Q x y m B (stopTime s t)

theorem profile_continuous (Q : Input) (x y m : ℝ) (B : Triple) (s : Cell L → ℝ) :
    Continuous (profileRoad Q x y m B s) := by
  unfold profileRoad rampH rampCell stopTime
  fun_prop

theorem profile_start (hs : Slow s) :
    profileRoad Q x y m B s 0 = homotopy Q x y m B L 0 := by
  rw [profileRoad,stop_zero hs]
  rfl

theorem profile_end (hs : Slow s) : profileRoad Q x y m B s 1 = rampH Q x y m B s := by
  rw [profileRoad,stop_one hs]

/-- The same plane covariance for all stopping profiles, transports and band states. -/
def ProfileLimit (Q : Input) (x y m : ℝ) (B : Triple) : Prop :=
  ∀ (u v : ℕ × ℕ) (a b : Fin 2) (ε : ℝ), 0 < ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ s : Cell L → ℝ, Slow s →
      ∀ A d, Follows (profileRoad Q x y m B s) A d → ∀ t G R,
        Diagonalizes (profileRoad Q x y m B s t) G → InBand G R →
        ‖covariance (A t) R (endpoint L u a) (endpoint L v b) -
          coefficient (occupied x y m) u v a b‖ ≤ ε

/-- The constants precede the volume, the entire spatial profile and time. -/
def Spatial (Q : Input) (M e σ : ℝ) : Prop :=
  0 < M ∧ ∃ (x y m : ℝ) (B : Triple), 0 < m*σ ∧
    Effective.line x y m σ ∧ Road Q M x y m B ∧ ProfileLimit Q x y m B ∧
    ∃ (a F : ℝ) (d : ℕ → ℝ), 0 < a ∧ 0 < F ∧ (∀ n, 0 ≤ d n) ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ s : Cell L → ℝ, Slow s →
        let H := profileRoad Q x y m B s
        Continuous H ∧ H 0 = Q.unit • exactH L x y m ∧ H 1 = rampH Q x y m B s ∧
        (∃ A, Follows H A d) ∧ Sheets (occupied x y m) H ∧
        ∀ t, SpinBand (H t) Q.energy a F ∧ Separated (H t) M e

end Claim
end Kitaev
