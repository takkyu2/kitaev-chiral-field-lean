module

public import Chiral.GraphShift
public import Chiral.Deficiency

/-!
# Self-adjointness from a dense core of analytic vectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AnalyticCore
open Filter
open scoped MatrixOrder

open Topology
variable {A E : Type} [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {j : A →ₗ[ℂ] E} {T : Module.End ℂ A} {x y : A} {f g : E}
variable {z : ℂ} {t s C a b : ℝ} {n k m : ℕ}

variable [CompleteSpace E]

theorem shift_onto (hd : DenseRange j) (h : Symmetric j T)
    (hc : 0 ≤ C) (hb : SeriesBound j T C)
    (hz : conj z = -z) (hn : ‖z‖ = 1) :
    Function.Surjective (shift j T z) := by
  have : IsClosed ((shift j T z).range : Set E) := shift_closed h hz hn
  have : CompleteSpace ↥(shift j T z).range := IsClosed.completeSpace_coe
  have hr : (shift j T z).range = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal'] at hf
    apply deficiency_zero hd (h.rotate hz) hc (hb.rotate hn)
    intro x
    let p : graph j T := ⟨(j x,j (T x)),in_graph j T x⟩
    have hx := hf _ (LinearMap.mem_range.mpr ⟨p,rfl⟩)
    rw [shift_apply,inner_sub_right,sub_eq_zero] at hx
    rw [LinearMap.smul_apply,map_smul]
    exact hx
  exact LinearMap.range_eq_top.mp hr

theorem adjoint_core (hd : DenseRange j) (h : Symmetric j T)
    (hc : 0 ≤ C) (hb : SeriesBound j T C) (f g : E) :
    (f,g) ∈ graph j T ↔ ∀ x, inner ℂ f (j (T x)) = inner ℂ g (j x) := by
  constructor
  · exact fun hw x => (h.extended hw (in_graph j T x)).symm
  intro hw
  obtain ⟨p,hp⟩ := shift_onto hd h hc hb Complex.conj_I Complex.norm_I (Complex.I • g - f)
  rw [shift_apply] at hp
  have he : Complex.I • (g - p.val.2) = f - p.val.1 := by
    rw [smul_sub]
    calc
      _ = (Complex.I • g - f) - (Complex.I • p.val.2 - p.val.1) + (f - p.val.1) := by abel
      _ = _ := by rw [hp,sub_self,zero_add]
  have hf : f - p.val.1 = 0 := by
    apply deficiency_zero hd (h.rotate (z := -Complex.I) (by simp)) hc (hb.rotate (by simp))
    intro x
    rw [LinearMap.smul_apply,map_smul,inner_smul_right,inner_sub_left,hw,
      ← h.extended p.property (in_graph j T x),← inner_sub_left]
    rw [← he,inner_smul_left,Complex.conj_I]
  have hg : g - p.val.2 = 0 := by
    rw [hf] at he
    exact (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  rw [sub_eq_zero.mp hf,sub_eq_zero.mp hg]
  exact p.property

theorem adjoint_graph (hd : DenseRange j) (h : Symmetric j T)
    (hc : 0 ≤ C) (hb : SeriesBound j T C) (f g : E) :
    (f,g) ∈ graph j T ↔ ∀ u v, (u,v) ∈ graph j T → inner ℂ f v = inner ℂ g u := by
  refine ⟨fun hw u v hv => (h.extended hw hv).symm,fun hw => ?_⟩
  exact (adjoint_core hd h hc hb _ _).mpr fun x => hw _ _ (in_graph j T x)

end AnalyticCore
end Kitaev
