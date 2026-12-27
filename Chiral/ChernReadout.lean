module

public import Chiral.HaarTest
public import Chiral.Chern

/-!
# The bulk string data determine the projector and its degree
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open MeasureTheory
open scoped Topology
variable {V W : Symbol} {a b : Fin 2} {u v : ℕ × ℕ} {ε : ℝ}

theorem symbol_ext (hw : RegularSymbol W) (hv : RegularSymbol V) (hs : SameCoefficients W V)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw' : ‖w‖ = 1) : W z w = V z w := by
  ext a b
  let d : TrigSpace := ⟨fun t => W t.1 t.2 a b - V t.1 t.2 a b,(hw a b).sub (hv a b)⟩
  have hd : d = 0 := by
    apply modes_zero
    intro u v c
    have he : (fun t => (term u v c * d) t) =
        fun t => c * (kernel W u v a b t - kernel V u v a b t) := by
      funext t
      simp only [term,d,ContinuousMap.coe_mk,ContinuousMap.mul_apply,kernel]
      ring
    rw [torusMean,he,integral_const_mul,integral_sub (finite_area (kernel_cont hw _ _ _ _))
      (finite_area (kernel_cont hv _ _ _ _))]
    change c * (coefficient W u v a b - coefficient V u v a b) = 0
    rw [hs u v,sub_self,mul_zero]
  exact sub_eq_zero.mp (DFunLike.congr_fun hd (⟨z,mem_sphere_zero_iff_norm.mpr hz⟩,
    ⟨w,mem_sphere_zero_iff_norm.mpr hw'⟩))

theorem chern_ext (h : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → W z w = V z w) :
    chern W = chern V := by
  have hn : northSet W = northSet V := by
    ext p
    change p ∈ torus ∧ W p.1 p.2 = north ↔ p ∈ torus ∧ V p.1 p.2 = north
    exact and_congr_right fun hp => by rw [h _ _ hp.1 hp.2]
  have ht (z : ℂ) (u : ℝ) (hz : ‖z‖ = 1) : ‖turnPhase z u‖ = 1 := by
    simp [turnPhase,hz,Complex.norm_exp]
  have hj (p : ℂ × ℂ) (hp : p ∈ northSet V) : jacobian W p.1 p.2 = jacobian V p.1 p.2 := by
    have h₁ : tangent₁ W p.1 p.2 = tangent₁ V p.1 p.2 := by
      apply congrArg (fun f : ℝ → ℂ => deriv f 0)
      funext t
      rw [Bloch.coord,Bloch.coord,h _ _ (ht _ _ hp.1.1) hp.1.2]
    have h₂ : tangent₂ W p.1 p.2 = tangent₂ V p.1 p.2 := by
      apply congrArg (fun f : ℝ → ℂ => deriv f 0)
      funext t
      rw [Bloch.coord,Bloch.coord,h _ _ hp.1.1 (ht _ _ hp.1.2)]
    rw [jacobian,jacobian,h₁,h₂]
  have hc (f : ℝ → Prop) : {p ∈ northSet W | f (jacobian W p.1 p.2)} =
      {p ∈ northSet V | f (jacobian V p.1 p.2)} := by
    rw [hn]
    exact Set.ext fun p => and_congr_right fun hp => by rw [hj p hp]
  rw [chern,chern,hc (0 < ·),hc (· < 0)]

theorem chern_from_pairs (hw : RegularSymbol W) (hv : RegularSymbol V) (hs : SameCoefficients W V) :
    chern W = chern V := chern_ext fun _ _ => symbol_ext hw hv hs

end Effective
end Kitaev
