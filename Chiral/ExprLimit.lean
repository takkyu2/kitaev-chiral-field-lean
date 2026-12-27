module

public import Chiral.PhysicalLimit

/-!
# All finite spin expressions and the periodic state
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

set_option maxHeartbeats 800000 in
theorem Common.eval (h : Common Q) (X : Expr) :
    ∃ z, Tendsto (meas X) (readings Q) (𝓝 z) := by
  apply pair_criterion (p := fun _ _ => True) (fun _ => Eventually.of_forall (fun _ => trivial))
  intro w hw
  let d := duoOf w (fun n z => (hw n z).1)
  let S : Items d := fun n z => (w n z).R
  have ht (z) : Tendsto (fun n => w n z) atTop (readings Q) :=
    tendsto_comap_iff.mpr (d.grows z)
  have he : Agrees (trials S) := by
    refine ⟨⟨1,zero_le_one,fun n z A =>
      (norm_mean_le (w n z).state.1 A).trans_eq (one_mul _).symm⟩,?_⟩
    intro l
    obtain ⟨c,hc⟩ := h l
    have hh := (hc.comp (ht false)).sub (hc.comp (ht true))
    rw [sub_self] at hh
    exact hh
  exact (Expr.paired d X).test he

def periodic (Q : Input) (X : Expr) := limUnder (readings Q) (meas X)

theorem Common.state_limit (h : Common Q) (X : Expr) :
    Tendsto (meas X) (readings Q) (𝓝 (periodic Q X)) :=
  tendsto_nhds_limUnder (h.eval X)

def Expr.weight : Expr → ℝ
  | .one | .atom _ => 1
  | .scale z X => ‖z‖ * X.weight
  | .add X Y => X.weight + Y.weight
  | .mul X Y => X.weight * Y.weight
  | .adj X => X.weight

theorem Expr.budget (X : Expr) (t : View) : ‖X.eval t‖ ≤ X.weight := by
  induction X with
  | atom i => exact (norm_σ _ _).le
  | one => exact norm_one.le
  | scale z X ih =>
    rw [eval,weight,norm_smul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
  | add X Y ih ik => exact (norm_add_le _ _).trans (add_le_add ih ik)
  | mul X Y ih ik =>
    exact (norm_mul_le (X.eval t) (Y.eval t)).trans
      (mul_le_mul ih ik (norm_nonneg _) ((norm_nonneg _).trans ih))
  | adj X ih => rwa [eval,weight,norm_star]

theorem Common.identity (h : Common Q) : periodic Q .one = 1 := by
  apply tendsto_nhds_unique (h.state_limit .one)
  exact tendsto_const_nhds.congr (fun w => (mean_one w.state.1).symm)

theorem Common.linear (h : Common Q) (X Y : Expr) (z : ℂ) :
    periodic Q (X.add (Y.scale z)) = periodic Q X + z * periodic Q Y := by
  apply tendsto_nhds_unique (h.state_limit _)
  apply ((h.state_limit X).add ((h.state_limit Y).const_mul z)).congr
  intro w
  simp [meas,Expr.eval,mean_add,mean_smul]

theorem Common.adjoint (h : Common Q) (X : Expr) :
    periodic Q X.adj = star (periodic Q X) := by
  apply tendsto_nhds_unique (h.state_limit _)
  exact (h.state_limit X).star.congr fun w => (mean_conjTranspose w.state.1 _).symm

end SpinLimit
end Kitaev
