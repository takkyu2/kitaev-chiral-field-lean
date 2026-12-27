module

public import Chiral.VectorCompletion

/-!
# Bounded left action of the local spin algebra on the completion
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

def left (h : Common Q) (X : Expr) : Module.End ℂ (LocalVec h) where
  toFun x := (⟨fun w => X.eval w.t * values h x w,by
    obtain ⟨Y,hY⟩ := represent x
    refine ⟨X.mul Y,?_⟩
    filter_upwards [hY] with w hw
    rw [hw,Expr.eval]⟩ : ↥(sections Q))
  map_add' x y := by
    apply values_inj h
    funext w
    change X.eval w.t * values h (x+y) w =
      X.eval w.t * values h x w + X.eval w.t * values h y w
    rw [map_add,Pi.add_apply,mul_add]
  map_smul' z x := by
    apply values_inj h
    funext w
    change X.eval w.t * values h (z • x) w = z • (X.eval w.t * values h x w)
    rw [map_smul,Pi.smul_apply,Matrix.mul_smul]

theorem left_eval (X : Expr) (x : LocalVec h) (w : Reading Q) :
    values h (left h X x) w = X.eval w.t * values h x w := rfl

open Coupled

theorem gram_product {d : Type} [Fintype d] [DecidableEq d] {R A B : Op d} {c : ℝ}
    (hr : State R) (ha : ‖A‖ ≤ c) :
    (mean R (star (A*B) * (A*B))).re ≤ c^2 * (mean R (star B * B)).re := by
  have he := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [sq,← CStarRing.norm_star_mul_self,CStarAlgebra.norm_le_iff_le_algebraMap _
    (sq_nonneg _) (star_mul_self_nonneg _),Algebra.algebraMap_eq_smul_one] at he
  have hb := re_mean_mono hr (dress_mono (star B) he)
  rwa [dress,dress,star_star,Matrix.mul_smul,Matrix.smul_mul,mul_one,← Complex.coe_smul,mean_smul,
    Complex.re_ofReal_mul,← mul_assoc,← star_mul,mul_assoc (star (A * B))] at hb

theorem left_bound (X : Expr) (x : LocalVec h) :
    ‖left h X x‖ ≤ |X.weight| * ‖x‖ := by
  have hn (u : LocalVec h) : ‖u‖^2 = (gram u u).re := by
    have he : ‖j h u‖ = ‖u‖ := UniformSpace.Completion.norm_coe u
    rw [← he,norm_sq_j]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,hn,hn]
  apply le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp (gram_limit _ _))
    (((Complex.continuous_re.tendsto _).comp (gram_limit _ _)).const_mul _)
  filter_upwards with w
  exact gram_product (B := values h x w) w.state.1 (X.budget w.t)

def rep (h : Common Q) (X : Expr) : Hilbert h →L[ℂ] Hilbert h :=
  ((left h X).mkContinuous |X.weight| (left_bound X)).completion

theorem rep_j (X : Expr) (x : LocalVec h) : rep h X (j h x) = j h (left h X x) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem rep_psi (h : Common Q) (X Y : Expr) : rep h X (psi h Y) = psi h (X.mul Y) := by
  rw [psi,rep_j]
  exact psi_eq (Eventually.of_forall (fun _ => rfl))

theorem rep_vacuum (h : Common Q) (X : Expr) : rep h X (vacuum h) = psi h X := by
  rw [vacuum,rep_psi]
  apply j_ext
  exact Eventually.of_forall fun w => by simp [values_local,Expr.eval]

theorem cyclic (h : Common Q) : DenseRange (fun X => rep h X (vacuum h)) := by
  simp only [rep_vacuum]
  exact dense_psi h

theorem expectation (h : Common Q) (X : Expr) :
    inner ℂ (vacuum h) (rep h X (vacuum h)) = periodic Q X := by
  rw [rep_vacuum,vacuum_inner]

end GNS
end Kitaev
