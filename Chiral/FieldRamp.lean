module

public import Chiral.SpinPhase
public import Chiral.Follows

/-!
# The microscopic polynomial path in the original physical units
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
open Continuation
variable {m : ℝ} {h : Triple} {T : SitePath L} {A : unitInterval → Obs L}

theorem center_scale (K h : Triple) (J κ : ℝ) (hu : 0 < u) (p : Cell L) :
    u • Propagation.center (Coupled.normalize u K) (J/u) (Coupled.normalize u h) (κ/u) p =
    Propagation.center K J h κ p := by
  simp only [Propagation.center,Coupled.normalize,smul_sub,smul_add,smul_neg,Finset.smul_sum,
    Complex.coe_smul,smul_smul,mul_div_cancel₀ _ hu.ne']

namespace Range
variable (hQ : Range Q q)
include hQ

theorem divide_eq (v : ℝ) : v/Q.energy/Q.den = v/Q.unit := by
  rw [Input.unit_eq hQ.pos]
  ring

theorem shifted_ratio (i : Axis) : ratio Q.shifted i = (Q.K i-Q.J)/Q.unit := by
  change Q.shifted i/Q.den = _
  rw [Input.shift_eq,hQ.divide_eq]

theorem scaled_exchange : Q.model.drive.K = Coupled.normalize Q.unit Q.K := by
  have hu := hQ.physical_pos
  change fullExchange (ratio Q.shifted 0) (ratio Q.shifted 1) (Q.J/Q.energy/Q.den) = _
  rw [hQ.shifted_ratio,hQ.shifted_ratio,hQ.divide_eq]
  funext i
  fin_cases i
  · change (Q.K 0-Q.J)/Q.unit+Q.J/Q.unit = Q.K 0/Q.unit
    ring
  · change (Q.K 1-Q.J)/Q.unit+Q.J/Q.unit = Q.K 1/Q.unit
    ring
  change 1+Q.J/Q.unit = Q.K 2/Q.unit
  field_simp
  unfold Input.unit
  ring

theorem linear (p : Cell L) (t : ℝ) :
    Q.unit • Q.model.drive.linear p t = Propagation.center (fun _ => Q.J) Q.J Q.h 0 p := by
  have hj : Q.model.drive.J = Q.J/Q.unit := hQ.divide_eq _
  have hh : Q.model.drive.field = Coupled.normalize Q.unit Q.h := funext fun i => hQ.divide_eq _
  rw [Drive.linear,frozen,hj,hh]
  have he := center_scale (fun _ => Q.J) Q.h Q.J 0 hQ.physical_pos p
  rw [zero_div] at he
  exact he

theorem finish (p : Cell L) (t : ℝ) :
    Q.unit • Q.model.drive.finish p t = Propagation.center Q.K Q.J Q.h Q.κ p := by
  have hj : Q.model.drive.J = Q.J/Q.unit := hQ.divide_eq _
  have hh : Q.model.drive.field = Coupled.normalize Q.unit Q.h := funext fun i => hQ.divide_eq _
  have hk : Q.model.drive.κ = Q.κ/Q.unit := hQ.divide_eq _
  rw [Drive.finish,frozen,hj,hh,hk,hQ.scaled_exchange]
  exact center_scale _ _ _ _ hQ.physical_pos _

theorem ramp_eq (p : Cell L) (t : ℝ) :
    rampCell Q Q.model.ax Q.model.ay Q.model.mass Q.model.drive.second p t =
      Q.unit • Q.model.drive.path p t := by
  simp only [rampCell,Drive.path,timed,Drive.cubic,Pi.add_apply,Pi.neg_apply,Complex.coe_smul,
    smul_add,smul_neg,smul_comm Q.unit t,hQ.finish,hQ.linear]
  rfl

theorem all_ramps (s : Cell L → ℝ) :
    rampH Q Q.model.ax Q.model.ay Q.model.mass Q.model.drive.second s = Q.path s := by
  simp only [rampH,hQ.ramp_eq,Input.path,put,Finset.smul_sum]

end Range

end WeakSpin
end Kitaev
