module

public import Chiral.LocalVectors

/-!
# The positive semidefinite scalar product from the periodic spin state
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

def finiteGram (x y : LocalVec h) (w : Reading Q) :=
  mean w.R (star (values h x w) * values h y w)

def gram (x y : LocalVec h) := limUnder (readings Q) (finiteGram x y)

theorem gram_from {x y : LocalVec h}
    (hx : ∀ᶠ w in readings Q, values h x w = X.eval w.t)
    (hy : ∀ᶠ w in readings Q, values h y w = Y.eval w.t) :
    Tendsto (finiteGram x y) (readings Q) (𝓝 (periodic Q (X.adj.mul Y))) := by
  apply (h.state_limit (X.adj.mul Y)).congr'
  filter_upwards [hx,hy] with w hx' hy'
  rw [finiteGram,hx',hy',meas,Expr.eval,Expr.eval]

theorem gram_limit (x y : LocalVec h) : Tendsto (finiteGram x y) (readings Q) (𝓝 (gram x y)) := by
  obtain ⟨_,hx⟩ := represent x
  obtain ⟨_,hy⟩ := represent y
  exact tendsto_nhds_limUnder ⟨_,gram_from hx hy⟩

theorem gram_star (x y : LocalVec h) : star (gram y x) = gram x y := by
  apply tendsto_nhds_unique (gram_limit y x).star
  apply (gram_limit x y).congr
  intro w
  have he : star (mean w.R (star (values h y w) * values h x w)) =
      mean w.R (star (star (values h y w) * values h x w)) :=
    (mean_conjTranspose w.state.1 _).symm
  rw [star_mul,star_star] at he
  exact he.symm

theorem gram_nonneg (x : LocalVec h) : 0 ≤ (gram x x).re := by
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (gram_limit x x))
  filter_upwards with w
  have he := Coupled.re_mean_mono w.state.1 (star_mul_self_nonneg (values h x w))
  rwa [show mean w.R 0 = 0 by simp [mean],Complex.zero_re] at he

theorem gram_add (x y w : LocalVec h) : gram (x+y) w = gram x w + gram y w := by
  apply tendsto_nhds_unique (gram_limit _ _)
  apply ((gram_limit x w).add (gram_limit y w)).congr
  intro s
  simp only [finiteGram,map_add,Pi.add_apply,star_add,add_mul,mean_add]

theorem gram_smul (x y : LocalVec h) (z : ℂ) : gram (z • x) y = star z * gram x y := by
  apply tendsto_nhds_unique (gram_limit _ _)
  apply ((gram_limit x y).const_mul (star z)).congr
  intro s
  simp only [finiteGram,map_smul,Pi.smul_apply,star_smul,Matrix.smul_mul,mean_smul]

@[instance_reducible] def gramCore (h : Common Q) : PreInnerProductSpace.Core ℂ (LocalVec h) where
  inner := gram
  conj_inner_symm := gram_star
  re_inner_nonneg := gram_nonneg
  add_left := gram_add
  smul_left := gram_smul

instance : SeminormedAddCommGroup (LocalVec h) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (gramCore h)

instance : InnerProductSpace ℂ (LocalVec h) := InnerProductSpace.ofCore (gramCore h)

end GNS
end Kitaev
