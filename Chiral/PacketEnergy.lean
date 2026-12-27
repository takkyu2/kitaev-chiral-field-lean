module

public import Chiral.SpinIntensity

/-!
# Energy and domain of finite spin wave packets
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {π : Expr → E →L[ℂ] E} {Ω : E}
variable {H : E →ₗ.[ℂ] E}

open Effective

theorem packet_perp (h : CyclicSpin Q π Ω) (X : Expr) (k : Momentum) (L : ℕ) :
    inner ℂ Ω (spinWave π Ω X k L) = 0 := by
  simp only [spinWave,packet,fluctuation,inner_sum,inner_smul_right,
    perpendicular h,mul_zero,Finset.sum_const_zero]

omit [CompleteSpace E] in
theorem packet_graph {V W : Tile → E} (k : Momentum) (L : ℕ)
    (h : ∀ p, (V p,W p) ∈ H.graph) : (packet V k L,packet W k L) ∈ H.graph := by
  have hh := H.graph.sum_mem (t := chart L)
    (fun p _ => H.graph.smul_mem (BulkCAR.mode p k) (h p))
  have he : (∑ p ∈ chart L, BulkCAR.mode p k • (V p,W p)) =
      (packet V k L,packet W k L) := by
    exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
  rwa [he] at hh

/-- A graph pair has real energy. -/
theorem energy_real (hs : IsSelfAdjoint H)
    {u v : E} (hv : (u,v) ∈ H.graph) : (inner ℂ u v).im = 0 := by
  have hd : Dense (H.domain : Set E) := hs.dense_domain
  rw [LinearPMap.isSelfAdjoint_def] at hs
  have he : (u,v) ∈ H.graph.adjoint := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hd,hs]
    exact hv
  have hc : conj (inner ℂ u v) = inner ℂ u v := by
    rw [inner_conj_symm]
    exact sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp he u v hv)
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  linarith

omit [CompleteSpace E] in
theorem energy_div_le {u v : E} (hi : (inner ℂ u v).im = 0)
    (hm : M * ‖u‖^2 ≤ (inner ℂ u v).re) (L : ℕ) :
    (M:ℂ) * (inner ℂ u u / ((L:ℂ)*L)) ≤ inner ℂ u v / ((L:ℂ)*L) := by
  have he : inner ℂ u v = ((inner ℂ u v).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  rw [he,inner_self_eq_norm_sq_to_K,← mul_div_assoc]
  have hb := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (L:ℝ)*L)
  simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_natCast] using! real_ineq hb

end Clustering
end Kitaev
