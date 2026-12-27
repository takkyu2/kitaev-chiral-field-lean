module

public import Chiral.PacketEnergy
public import Chiral.PlaneDerivation

/-!
# A pointwise lower bound on the spin energy sum in each momentum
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

theorem commute_translate (h : CyclicSpin Q π Ω) (p : Tile) (X : Expr) :
    π (derivation Q (translate p X)) = π (translate p (derivation Q X)) := by
  apply h.2.2.2.1
  filter_upwards [large_commutator Q (translate p X),
    (shift_tendsto p Q).eventually (large_commutator Q X)] with w hw hw'
  rw [hw,translated_eval,translated_eval]
  exact hw'.symm

theorem fluct_graph (h : CyclicSpin Q π Ω)
    (hΩ : (Ω,0) ∈ H.graph) (ha : ∀ X, (π X Ω,π (derivation Q X) Ω) ∈ H.graph)
    (X : Expr) (p : Tile) :
    (fluctuation π Ω X p,π (translate p (derivation Q X)) Ω) ∈ H.graph := by
  have hh := H.graph.sub_mem (ha (translate p X))
    (H.graph.smul_mem (expect π Ω (translate p X)) hΩ)
  simpa only [fluctuation,fluct,Prod.smul_mk,smul_zero,Prod.mk_sub_mk,sub_zero,
    commute_translate h] using hh

/-- The first moment of the spin spectrum bounds the static structure factor
by the spectral gap of the periodic spin Hamiltonian. -/
theorem OnPlane.energy {g : ℝ} (hp : OnPlane Q M a F π Ω) (h : CyclicSpin Q π Ω)
    (hm : 0 < M) (hf : 0 < F) (hr : 0 < localRate Q M a)
    (hs : IsSelfAdjoint H) (hΩ : (Ω,0) ∈ H.graph)
    (ha : ∀ X, (π X Ω,π (derivation Q X) Ω) ∈ H.graph)
    (hb : ∀ u v, (u,v) ∈ H.graph →
      g * (‖u‖^2 - ‖inner ℂ Ω u‖^2) ≤ (inner ℂ u v).re)
    (X : Expr) (k : Momentum) :
    (g:ℂ) * structureFactor π Ω X.adj X k ≤
      structureFactor π Ω X.adj (derivation Q X) k := by
  let V (p : Tile) := π (translate p (derivation Q X)) Ω
  have ht : Tendsto (fun L : ℕ => inner ℂ (spinWave π Ω X k L) (packet V k L) / ((L:ℂ)*L))
      atTop (𝓝 (structureFactor π Ω X.adj (derivation Q X) k)) := by
    apply packet_mean _ _ _ _ (hp.absolute hm hf hr X.adj (derivation Q X)).of_norm
    intro p q
    unfold V
    rw [fluctuation,inner_fluct h]
    exact hp.difference X.adj (derivation Q X) p q
  apply le_of_tendsto_of_tendsto ((hp.packets h hm hf hr X X k).const_mul _) ht
  filter_upwards with L
  have hv : (spinWave π Ω X k L,packet V k L) ∈ H.graph :=
    packet_graph k L (fluct_graph h hΩ ha X)
  have hh := hb _ _ hv
  rw [packet_perp h,norm_zero,zero_pow (by omega : 2 ≠ 0),sub_zero] at hh
  exact energy_div_le (energy_real hs hv) hh L

end Clustering
end Kitaev
