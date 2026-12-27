module

public import Chiral.Flatten
public import Chiral.Fourier
public import Chiral.Energy

/-!
# Two-band spectral calculus in a common orbital basis
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Matter
open FluxBound Majorana
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {U : Op ι} {A : ι → Op (Fin 2)} {v : ι → ℝ}

theorem bundle_one (hu : U ∈ unitary (Op ι)) : bundle U (fun _ => 1) = 1 := by
  rw [bundle,fibres_one,dress_one (twice_unit hu)]

theorem bundle_add (U : Op ι) (A B : ι → Op (Fin 2)) :
    bundle U (fun i => A i + B i) = bundle U A + bundle U B := by
  rw [bundle,bundle,bundle,fibres_add,dress_add]

theorem bundle_sub (U : Op ι) (A B : ι → Op (Fin 2)) :
    bundle U (fun i => A i - B i) = bundle U A - bundle U B := by
  rw [bundle,bundle,bundle,fibres_sub,dress_sub]

theorem bundle_mul (hu : U ∈ unitary (Op ι)) (A B : ι → Op (Fin 2)) :
    bundle U (fun i => A i * B i) = bundle U A * bundle U B := by
  rw [bundle,bundle,bundle,fibres_mul,dress_mul (twice_unit hu)]

theorem bundle_smul (U : Op ι) (A : ι → Op (Fin 2)) (r : ℝ) :
    bundle U (fun i => r • A i) = r • bundle U A := by
  rw [bundle,bundle,fibres_smul,dress_smul]

theorem bundle_star (U : Op ι) (A : ι → Op (Fin 2)) :
    bundle U (fun i => star (A i)) = star (bundle U A) := by
  rw [bundle,bundle,fibres_star,dress_star]

theorem bundle_real (U : Op ι) (v : ι → ℝ) :
    bundle U (fun i => v i • (1:Op (Fin 2))) = twice (dress U (rd v)) := by
  rw [bundle,fibres_rd,twice_dress]

theorem bundle_pos (U : Op ι) (h : ∀ i, 0 ≤ v i) :
    0 ≤ bundle U (fun i => v i • (1:Op (Fin 2))) := by
  rw [bundle_real]
  exact block_pos (dress_nonneg _ (rd_pos h)) (dress_nonneg _ (rd_pos h))

theorem bundle_order (U : Op ι) {u v : ι → ℝ} (h : ∀ i, u i ≤ v i) :
    bundle U (fun i => u i • (1:Op (Fin 2))) ≤ bundle U (fun i => v i • (1:Op (Fin 2))) := by
  rw [← sub_nonneg,← bundle_sub]
  simp_rw [← sub_smul]
  exact bundle_pos U fun i => sub_nonneg.mpr (h i)

theorem bundle_unit (hu : U ∈ unitary (Op ι)) (h : ∀ i, 0 < v i) :
    IsUnit (bundle U (fun i => v i • (1:Op (Fin 2)))) := by
  have he : bundle U (fun i => v i • (1:Op (Fin 2))) *
      bundle U (fun i => (v i)⁻¹ • (1:Op (Fin 2))) = 1 := by
    rw [← bundle_mul hu]
    simp only [Matrix.smul_mul,one_mul,smul_inv_smul₀ (h _).ne',bundle_one hu]
  exact isUnit_of_mul_isUnit_left (he.symm ▸ isUnit_one : IsUnit (_ * bundle U
    (fun i => (v i)⁻¹ • (1:Op (Fin 2)))))

structure Paired (A : ι → Op (Fin 2)) (v : ι → ℝ) : Prop where
  herm : ∀ i, star (A i) = A i
  sq : ∀ i, A i * A i = (v i)^2 • (1:Op (Fin 2))
  pos : ∀ i, 0 < v i

theorem Paired.star (h : Paired A v) (U : Op ι) : star (bundle U A) = bundle U A := by
  simp only [← bundle_star,h.herm]

theorem Paired.mag (h : Paired A v) (hu : U ∈ unitary (Op ι)) :
    magnitude (bundle U A) = bundle U (fun i => v i • (1:Op (Fin 2))) := by
  apply CFC.sqrt_unique
  · rw [h.star,← bundle_mul hu,← bundle_mul hu]
    simp only [h.sq,Matrix.smul_mul,one_mul,smul_smul,pow_two]
  exact bundle_pos _ fun i => (h.pos i).le

theorem Paired.unit (h : Paired A v) (hu : U ∈ unitary (Op ι)) : IsUnit (bundle U A) := by
  have hh := bundle_unit hu h.pos
  rw [← h.mag hu] at hh
  have hs := hh.mul hh
  rw [mag_sq (h.star U)] at hs
  exact isUnit_of_mul_isUnit_left hs

theorem Paired.sign (h : Paired A v) (hu : U ∈ unitary (Op ι)) :
    flatSign (bundle U A) = bundle U (fun i => (v i)⁻¹ • A i) := by
  apply (mag_unit (h.star U) (h.unit hu)).mul_left_inj.mp
  rw [flatSign_mul (h.star U) (h.unit hu),h.mag hu,← bundle_mul hu]
  simp only [Matrix.mul_smul,mul_one,smul_inv_smul₀ (h.pos _).ne']

theorem Paired.lower (h : Paired A v) (hu : U ∈ unitary (Op ι)) {r : ℝ} (hr : ∀ i, r ≤ v i) :
    r • (1:Op (ι ⊕ ι)) ≤ magnitude (bundle U A) := by
  rw [h.mag hu,← bundle_one hu,← bundle_smul]
  exact bundle_order U hr

end Matter
end Kitaev
