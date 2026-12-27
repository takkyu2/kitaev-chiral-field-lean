module

public import Chiral.WatchMove
public import Chiral.Route

/-!
# Two-sided locality estimates that survive composition and limits
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}

def Spreads (U : Obs L) (f : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ {n p s X a}, Watches p 1 s n X a →
    Watches p 1 s n (dress U X) (a * Real.exp (f n*t))

theorem spreads_one (L : ℕ) [NeZero L] (f : ℕ → ℝ) : Spreads (1 : Obs L) f 0 := by
  intro n p s X a hx
  simpa [dress] using hx

theorem compose (U V X : Obs L) : dress (V*U) X = dress V (dress U X) := by
  simp only [dress,star_mul,mul_assoc]

theorem Spreads.trans (h : Spreads U f t) (k : Spreads V f u) : Spreads (V*U) f (t+u) := by
  intro n p s X a hx
  rw [compose,mul_add,Real.exp_add,← mul_assoc]
  exact k (h hx)

theorem Spreads.limit {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Obs L} {T : ι → ℝ}
    (hu : Tendsto A l (𝓝 U)) (ht : Tendsto T l (𝓝 t))
    (h : ∀ᶠ i in l, Spreads (A i) f (T i)) : Spreads U f t := by
  intro n p s X a hx o
  have hd : Tendsto (fun i => dress (A i) X) l (𝓝 (dress U X)) :=
    (hu.mul tendsto_const_nhds).mul hu.star
  have hp := ((probe o 1).continuous.tendsto _).comp hd
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul hp.norm)
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht).rexp)
    (h.mono fun i hi => hi hx o)

structure Control (U : Obs L) (f : ℕ → ℝ) (b t : ℝ) : Prop where
  unit : U ∈ unitary (Obs L)
  close : ‖U - 1‖ ≤ b*t
  forward : Spreads U f t
  reverse : Spreads (star U) f t

namespace Control

theorem one (L : ℕ) [NeZero L] (f : ℕ → ℝ) (b : ℝ) : Control (1 : Obs L) f b 0 :=
  ⟨OneMemClass.one_mem _,by simp,spreads_one _ _,by rw [star_one]; exact spreads_one _ _⟩

theorem trans (h : Control U f b t) (k : Control V f b u) : Control (V*U) f b (t+u) := by
  refine ⟨(unitary _).mul_mem k.unit h.unit,?_,Spreads.trans h.forward k.forward,?_⟩
  · apply (norm_sub_le_norm_sub_add_norm_sub _ V _).trans
    have hi : V*U-V = V*(U-1) := by rw [mul_sub,mul_one]
    have he : ‖V*(U-1)‖ = ‖U-1‖ := CStarRing.norm_coe_unitary_mul ⟨_,k.unit⟩ _
    rw [hi,he,mul_add]
    exact add_le_add h.close k.close
  rw [star_mul,add_comm]
  exact Spreads.trans k.reverse h.reverse

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Obs L} {T : ι → ℝ}
    (hu : Tendsto A l (𝓝 U)) (ht : Tendsto T l (𝓝 t))
    (h : ∀ᶠ i in l, Control (A i) f b (T i)) : Control U f b t := by
  refine ⟨⟨?_,?_⟩,?_,Spreads.limit hu ht (h.mono fun _ hi => hi.forward),
    Spreads.limit hu.star ht (h.mono fun _ hi => hi.reverse)⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hu.star.mul hu) tendsto_const_nhds
      (h.mono fun i hi => hi.unit.1)
  · exact tendsto_nhds_unique_of_eventuallyEq (hu.mul hu.star) tendsto_const_nhds
      (h.mono fun i hi => hi.unit.2)
  exact le_of_tendsto_of_tendsto (hu.sub tendsto_const_nhds).norm (tendsto_const_nhds.mul ht)
    (h.mono fun _ hi => hi.close)

end Control

end Continuation
end Kitaev
