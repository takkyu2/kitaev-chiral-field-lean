module

public import Chiral.ParityFilter
public import Chiral.Collect
public import Chiral.UniformFilter

/-!
# Real multilinearity and finite sums for the polarized filters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

variable {ι : Type}

theorem act_scale (H : Obs L) (D : Frame (Space L)) (f : ℝ → ℝ) (c : ℝ) (X : Obs L) :
    act H D f (c • X) = c • act H D f X := by
  simpa only [Complex.coe_smul] using act_scalar H D f c X

theorem bicom_sum1 (S : Finset ι) (F : ι → Obs L) :
    bicom x y w (∑ i ∈ S, F i) Y = ∑ i ∈ S, bicom x y w (F i) Y := by
  simp only [bicom,slow,tilt,channel,Frequency.generator,act_sum,bracket,Finset.mul_sum,
    Finset.sum_mul,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]

theorem bicom_real1 (c : ℝ) :
    bicom x y w (c • X) Y = c • bicom x y w X Y := by
  simp only [bicom,slow,tilt,channel,Frequency.generator,act_scale,bracket,Matrix.smul_mul,
    Matrix.mul_smul,← smul_add,← smul_sub,smul_comm c]

theorem bicom_add1 :
    bicom x y w (X+V) Y = bicom x y w X Y + bicom x y w (V) Y := by
  simp only [bicom,slow,tilt,channel,Frequency.generator,act_plus,bracket,add_mul,mul_add,
    smul_add,smul_sub]; abel

theorem bicom_sum2 (S : Finset ι) (F : ι → Obs L) :
    bicom x y w X (∑ i ∈ S, F i) = ∑ i ∈ S, bicom x y w X (F i) := by
  simp only [bicom,slow,tilt,channel,Frequency.generator,act_sum,bracket,Finset.mul_sum,
    Finset.sum_mul,Finset.smul_sum,← Finset.sum_sub_distrib]

theorem bicom_real2 (c : ℝ) :
    bicom x y w X (c • Y) = c • bicom x y w X Y := by
  simp only [bicom,slow,tilt,channel,Frequency.generator,act_scale,bracket,Matrix.smul_mul,
    Matrix.mul_smul,← smul_sub,smul_comm c]

theorem bicom_add2 :
    bicom x y w X (Y+V) = bicom x y w X Y + bicom x y w X (V) := by
  simp only [bicom,slow,tilt,channel,Frequency.generator,act_plus,bracket,add_mul,mul_add,
    smul_add,smul_sub]; abel

theorem tricom_sum1 (S : Finset ι) (F : ι → Obs L) :
    tricom x y w (∑ i ∈ S, F i) Y Z = ∑ i ∈ S, tricom x y w (F i) Y Z := by
  simp only [tricom,slow,tilt,channel,Frequency.generator,act_sum,bracket,Finset.mul_sum,
    Finset.sum_mul,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]

theorem tricom_real1 (c : ℝ) :
    tricom x y w (c • X) Y Z = c • tricom x y w X Y Z := by
  simp only [tricom,slow,tilt,channel,Frequency.generator,act_scale,bracket,Matrix.smul_mul,
    Matrix.mul_smul,← smul_add,← smul_sub,smul_comm c]

theorem tricom_sum2 (S : Finset ι) (F : ι → Obs L) :
    tricom x y w X (∑ i ∈ S, F i) Z = ∑ i ∈ S, tricom x y w X (F i) Z := by
  simp only [tricom,slow,tilt,channel,Frequency.generator,act_sum,bracket,Finset.mul_sum,
    Finset.sum_mul,Finset.smul_sum,← Finset.sum_sub_distrib]

theorem tricom_real2 (c : ℝ) :
    tricom x y w X (c • Y) Z = c • tricom x y w X Y Z := by
  simp only [tricom,slow,tilt,channel,Frequency.generator,act_scale,bracket,Matrix.smul_mul,
    Matrix.mul_smul,← smul_sub,smul_comm c]

theorem tricom_sum3 (S : Finset ι) (F : ι → Obs L) :
    tricom x y w X Y (∑ i ∈ S, F i) = ∑ i ∈ S, tricom x y w X Y (F i) := by
  simp only [tricom,slow,tilt,channel,Frequency.generator,act_sum,bracket,Finset.mul_sum,
    Finset.sum_mul,Finset.smul_sum,← Finset.sum_sub_distrib]

theorem tricom_real3 (c : ℝ) :
    tricom x y w X Y (c • Z) = c • tricom x y w X Y Z := by
  simp only [tricom,slow,tilt,channel,Frequency.generator,act_scale,bracket,Matrix.smul_mul,
    Matrix.mul_smul,← smul_sub,smul_comm c]

end PlaneSpin
end Kitaev
