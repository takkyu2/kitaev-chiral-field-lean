module

public import Chiral.ExprLimit
public import Chiral.PlaneDerivation

/-!
# Energy inequality on the full local complex spin algebra
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Frequency Scale Thermal Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {M : Drive} {j k n : ℕ} {g t u c b ε : ℝ}
variable {R H : Obs L} {D F : Frame (Space L)}
open PlaneSpin WeakSpin Schedule
variable {Q : Input} {C q r τ a x y κ : ℝ} {l : List Letter}
variable {X Y Z : Expr} {z : ℂ}

open Excitation

def varianceAt (Q : Input) (X : Expr) :=
  (periodic Q (X.adj.mul X)).re - ‖periodic Q X‖^2

def workAt (Q : Input) (X : Expr) :=
  (periodic Q (X.adj.mul (derivation Q X))).re

theorem Common.variance (h : Common Q) (X : Expr) :
    Tendsto (fun w : Reading Q => Excitation.variance w.R (X.eval w.t))
      (readings Q) (𝓝 (varianceAt Q X)) :=
  ((Complex.continuous_re.tendsto _).comp (h.state_limit (X.adj.mul X))).sub ((h.state_limit X).norm.pow 2)

theorem Common.work (h : Common Q) (X : Expr) :
    Tendsto (fun w : Reading Q => Excitation.work (Q.H w.t.side) w.R (X.eval w.t))
      (readings Q) (𝓝 (workAt Q X)) := by
  apply ((Complex.continuous_re.tendsto _).comp (h.state_limit (X.adj.mul (derivation Q X)))).congr'
  filter_upwards [large_commutator Q X] with w hw
  simp only [Function.comp_apply,meas,Expr.eval,hw,Excitation.work]

theorem periodic_gap (h : Common Q) (hp : Poincare Q) (X : Expr) :
    Q.M/2 * varianceAt Q X ≤ workAt Q X := by
  apply le_of_forall_pos_le_add
  intro ε he
  let e := ε/(X.weight^2+1)
  have hh : 0 < e := by unfold e; positivity
  apply le_of_tendsto_of_tendsto ((h.variance X).const_mul (Q.M/2)) ((h.work X).add_const ε)
  filter_upwards [(grows Q).eventually (hp e hh),
    (grows Q).eventually (eventually_ge_atTop (32*X.span))] with w hw hL
  apply (hw w.even w.F w.R w.diag w.state (w.t.center,false) (X.eval w.t)
    (widen (X.supported w.t) (by omega))).trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (X.budget w.t) 2) hh.le).trans
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh.le).trans_eq
    (div_mul_cancel₀ ε (by positivity))

end SpinLimit
end Kitaev
