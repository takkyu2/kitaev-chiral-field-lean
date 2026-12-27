module

public import Chiral.BallFourier

/-!
# Matrix elements of the centered local vectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Filter Topology PlaneSpin SpinLimit WeakSpin Claim BulkCAR Paths
open scoped MatrixOrder

variable {Q : Input} {M e a F : ℝ} {X Y : Expr} {p q : Tile}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {π : Expr → E →L[ℂ] E} {Ω : E}

theorem shift_twice (p q : Tile) (X : Expr) :
    translate p (translate q X) = translate (p+q) X := by
  induction X with
  | atom i => simp only [translate,add_assoc]
  | one => rfl
  | scale z X h | adj X h => simp only [translate,h]
  | add X Y h g | mul X Y h g => simp only [translate,h,g]

theorem OnPlane.difference (hp : OnPlane Q M a F π Ω) (X Y : Expr) (p q : Tile) :
    connectedPlane π Ω (translate p X) (translate q Y) = pairs π Ω X Y (q-p) := by
  unfold pairs connectedPlane
  rw [hp.1 p X,hp.1 q Y,hp.1 0 X,hp.1 (q-p) Y,← hp.1 p
    ((translate 0 X).mul (translate (q-p) Y)),translate,shift_twice,shift_twice,
    add_zero,show p+(q-p)=q by abel]

def fluct (π : Expr → E →L[ℂ] E) (Ω : E) (X : Expr) :=
  π X Ω - expect π Ω X • Ω

variable [CompleteSpace E]

theorem perpendicular (h : CyclicSpin Q π Ω) (X : Expr) :
    inner ℂ Ω (fluct π Ω X) = 0 := by
  rw [fluct,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,h.1]
  simp [expect]

theorem inner_fluct (h : CyclicSpin Q π Ω) (X Y : Expr) :
    inner ℂ (fluct π Ω X) (π Y Ω) = connectedPlane π Ω X.adj Y := by
  have hm := h.2.2.2.2.2.1
  have ha := h.2.2.2.2.2.2.2.2
  rw [fluct,inner_sub_left,inner_smul_left,connectedPlane,expect,expect,expect,expect,
    hm,mul_apply_eq_comp,ha,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]

theorem centered_inner (h : CyclicSpin Q π Ω) (X Y : Expr) :
    inner ℂ (fluct π Ω X) (fluct π Ω Y) = connectedPlane π Ω X.adj Y := by
  change inner ℂ _ (π Y Ω - expect π Ω Y • Ω) = _
  rw [inner_sub_right,inner_smul_right,← inner_conj_symm (fluct π Ω X) Ω,
    perpendicular h,map_zero,mul_zero,sub_zero,inner_fluct h]

end Clustering
end Kitaev
