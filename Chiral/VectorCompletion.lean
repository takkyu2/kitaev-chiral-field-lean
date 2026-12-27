module

public import Chiral.VectorGram

/-!
# Completing the state seminorm and factoring out the null space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace GNS
open Filter Frequency Paths WeakSpin SpinLimit
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {Q : Input} {h : Common Q} {X Y Z : Expr} {z : ℂ}
variable {x y w : LocalVec h}

open UniformSpace

abbrev Hilbert (h : Common Q) := Completion (LocalVec h)

def j (h : Common Q) : LocalVec h →ₗ[ℂ] Hilbert h :=
  (Completion.toComplₗᵢ : LocalVec h →ₗᵢ[ℂ] Hilbert h).toLinearMap

theorem dense_j (h : Common Q) : DenseRange (j h) := Completion.denseRange_coe

theorem inner_j (x y : LocalVec h) : inner ℂ (j h x) (j h y) = gram x y :=
  Completion.inner_coe x y

theorem norm_sq_j (x : LocalVec h) : ‖j h x‖^2 = (gram x x).re := by
  rw [← inner_j,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem j_bound {a : ℝ} (hv : ∀ᶠ w in readings Q, ‖values h x w‖ ≤ a) : ‖j h x‖ ≤ a := by
  have ha : 0 ≤ a := by
    obtain ⟨_,hw⟩ := hv.exists
    exact (norm_nonneg _).trans hw
  apply le_of_sq_le_sq _ ha
  rw [norm_sq_j]
  apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp (gram_limit x x))
  filter_upwards [hv] with w hw
  exact (Excitation.mean_square w.state.1 _).trans (pow_le_pow_left₀ (norm_nonneg _) hw 2)

theorem j_ext (hv : ∀ᶠ w in readings Q, values h x w = values h y w) : j h x = j h y := by
  rw [← sub_eq_zero,← map_sub,← norm_le_zero_iff]
  apply j_bound
  filter_upwards [hv] with w hw
  simp [hw]

def psi (h : Common Q) (X : Expr) := j h (localVec h X)

theorem psi_eq (hv : ∀ᶠ w in readings Q, values h x w = X.eval w.t) :
    j h x = psi h X := j_ext hv

theorem dense_psi (h : Common Q) : DenseRange (psi h) := by
  refine (dense_j h).mono ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨X,hX⟩ := represent x
  exact ⟨X,(psi_eq hX).symm⟩

theorem inner_psi (h : Common Q) (X Y : Expr) :
    inner ℂ (psi h X) (psi h Y) = periodic Q (X.adj.mul Y) := by
  rw [psi,psi,inner_j]
  exact tendsto_nhds_unique (gram_limit _ _)
    (gram_from (Eventually.of_forall (values_local h X)) (Eventually.of_forall (values_local h Y)))

def vacuum (h : Common Q) := psi h .one

theorem vacuum_inner (h : Common Q) (X : Expr) :
    inner ℂ (vacuum h) (psi h X) = periodic Q X := by
  rw [vacuum,inner_psi]
  apply tendsto_nhds_unique (h.state_limit _)
  apply (h.state_limit X).congr
  intro w
  simp [meas,Expr.eval]

theorem vacuum_unit (h : Common Q) : ‖vacuum h‖ = 1 := by
  have hv : inner ℂ (vacuum h) (vacuum h) = 1 := (vacuum_inner h .one).trans h.identity
  rw [inner_self_eq_norm_sq_to_K] at hv
  have hs := congrArg Complex.re hv
  simp [← Complex.ofReal_pow] at hs
  exact hs.resolve_right (by linarith [norm_nonneg (vacuum h)])

theorem vacuum_killed (h : Common Q) : D h (localVec h .one) = 0 := by
  apply values_inj h
  funext w
  simp [values_D,values_local,Expr.eval,bracket]

end GNS
end Kitaev
