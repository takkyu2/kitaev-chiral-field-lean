module

public import Chiral.FourthWork
public import Chiral.PeriodicSpace

/-!
# Transferring the upper fourth gap to the self-adjoint generator
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {M e a F b c u : ℝ}

open SpinLimit SpectralGap GNS

set_option synthInstance.maxSize 1024

theorem FiniteBand.core_edge (hb : FiniteBand Q M e) {h : Common Q} (x : LocalVec h) :
    upperGap Q * (‖j h x‖^2 - ‖inner ℂ (GNS.vacuum h) (j h x)‖^2) ≤
      (inner ℂ (j h x) (j h (D h x))).re := by
  obtain ⟨X,hX⟩ := represent x
  have he : ‖psi h X‖^2 = (periodic Q (X.adj.mul X)).re := by
    rw [← inner_psi h,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [psi_eq hX,psi_eq (represent_D hX),he,vacuum_inner,inner_psi]
  exact hb.local_work h X

theorem FiniteBand.gns_edge (hb : FiniteBand Q M e) (h : Common Q) :
    Data (generator h).graph (GNS.vacuum h) (upperGap Q) := by
  refine ⟨?_,?_,vacuum_unit h,ground h,?_⟩
  · rw [graph_eq]; exact AnalyticCore.closed _ _
  · rw [graph_eq]
    exact AnalyticCore.adjoint_graph (dense_j h) j_symm
      (mul_nonneg (by norm_num) (speed_nn Q)) j_analytic
  intro u v hv
  rw [graph_eq] at hv
  exact AnalyticCore.graph_bound hb.core_edge hv

/-- The unique periodic state has an isolated vacuum with spectral gap
at least the *upper* limit of the physical fourth gaps. Plane uses half
its mass argument as the gap, hence the factor two. -/
theorem Phase.upper_plane (h : Phase Q M e b) : Plane Q (2 * upperGap Q) := by
  have hc := h.2.1.common
  have hd := h.1.gns_edge hc
  refine ⟨Hilbert hc,inferInstance,inferInstance,inferInstance,rep hc,GNS.vacuum hc,generator hc,
    ⟨vacuum_unit hc,cyclic hc,fun X => by rw [expectation]; exact hc.state_limit X,
    fun _ _ => rep_eq hc,rep_one hc,rep_mul hc,rep_add hc,rep_smul hc,rep_adj hc⟩,selfAdjoint hc,
    ground hc,fun X _ _ => GNS.commutator X,?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨hd.bound,fun _ => hd.unique h.1.upper_pos,fun _ => hd.resolve⟩

end Claim
end Kitaev
