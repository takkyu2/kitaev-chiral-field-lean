module

public import Chiral.Block
public import Chiral.Cone

/-!
# One-particle operator as a polynomial of edge involutions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Matter
open FluxBound Bloch Real
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- One half of the Hermitian Majorana matrix on the A,B sublattices. -/
def link (A : Op ι) :=
  fromBlocks (0 : Op ι) (Complex.I • A) (star (Complex.I • A)) (0 : Op ι)

def loop (U V W : Op ι) := U*V + V*W + W*U
def current (U V W : Op ι) := Complex.I • (loop U V W - star (loop U V W))

def kinetic (x y : ℝ) (X Y : Op ι) :=
  link (1 : Op ι) + x • link X + y • link Y

def massOp (X Y : Op ι) := current (link X) (link Y) (link 1)

def generator (x y κ : ℝ) (X Y : Op ι) :=
  kinetic x y X Y + κ • massOp X Y

/-- The spectral variable for the moment polynomial is in the square of the energy. -/
def scaled (x y κ : ℝ) (X Y : Op ι) :=
  ((256:ℝ)⁻¹) • (generator x y κ X Y)^2

def magnitude {d : Type} [Fintype d] [DecidableEq d] (A : Op d) :=
  CFC.sqrt (star A * A)

def energy (x y κ : ℝ) (X Y : Op ι) :=
  -tr (magnitude (generator x y κ X Y)) / 2

variable {X Y U V W : Op ι} {x y κ : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem link_star (X : Op ι) : star (link X) = link X := by
  simp [link,star_eq_conjTranspose,fromBlocks_conjTranspose]

omit [DecidableEq ι] in
theorem link_product (X Y : Op ι) :
    link X * link Y = fromBlocks (X*star Y) 0 0 (star X*Y) := by
  have he : Complex.I * star Complex.I = 1 := scalar_phase _ Complex.norm_I
  have he' : star Complex.I * Complex.I = 1 := (mul_comm _ _).trans he
  simp only [link,fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,star_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,he',one_smul]

theorem link_unit (hX : X ∈ unitary (Op ι)) : link X ∈ unitary (Op (ι ⊕ ι)) := by
  constructor <;> rw [link_star,link_product,hX.1,hX.2,fromBlocks_one]

theorem kinetic_link (X Y : Op ι) (x y : ℝ) :
    kinetic x y X Y = link (1 + x • X + y • Y) := by
  simp only [kinetic,link,fromBlocks_add,fromBlocks_smul,smul_zero,zero_add,
    smul_add,star_add,star_smul,star_trivial x,star_trivial y,
    smul_comm Complex.I x,smul_comm Complex.I y]

omit [DecidableEq ι] in
theorem current_star (U V W : Op ι) : star (current U V W) = current U V W := by
  rw [current,star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,
    neg_smul,← smul_neg,neg_sub]

theorem generator_star (X Y : Op ι) (x y κ : ℝ) :
    star (generator x y κ X Y) = generator x y κ X Y := by
  rw [generator,star_add,kinetic_link,link_star,star_smul,star_trivial κ,massOp,current_star]

theorem scaled_pos (X Y : Op ι) (x y κ : ℝ) : 0 ≤ scaled x y κ X Y := by
  apply smul_nonneg (by norm_num : 0 ≤ (256:ℝ)⁻¹)
  simpa only [generator_star,sq] using star_mul_self_nonneg (generator x y κ X Y)

theorem scaled_root (X Y : Op ι) (x y κ : ℝ) :
    CFC.sqrt (scaled x y κ X Y) = ((16:ℝ)⁻¹) • magnitude (generator x y κ X Y) := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,magnitude,CFC.sqrt_mul_sqrt_self _
      (star_mul_self_nonneg _),generator_star,scaled,sq]
    norm_num
  exact smul_nonneg (by norm_num : 0 ≤ (16:ℝ)⁻¹) (CFC.sqrt_nonneg _)

section Bounds
variable [Nonempty ι]

theorem unit_norm (hu : U ∈ unitary (Op ι)) : ‖U‖ = 1 :=
  CStarRing.norm_coe_unitary ⟨U,hu⟩

theorem loop_norm (hu : U ∈ unitary (Op ι)) (hv : V ∈ unitary (Op ι))
    (hw : W ∈ unitary (Op ι)) : ‖loop U V W‖ ≤ 3 := by
  refine le_trans (norm_add_le _ _) ?_
  have h := norm_add_le (U*V) (V*W)
  rw [unit_norm ((unitary _).mul_mem hu hv),unit_norm ((unitary _).mul_mem hv hw)] at h
  rw [unit_norm ((unitary _).mul_mem hw hu)]
  linarith

theorem mass_norm (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    ‖massOp X Y‖ ≤ 6 := by
  have h := loop_norm (link_unit hX) (link_unit hY) (link_unit (ι := ι) (unitary _).one_mem)
  rw [massOp,current,norm_smul,Complex.norm_I,one_mul]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_star]
  linarith

theorem kinetic_norm (hx : Near x) (hy : Near y)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) : ‖kinetic x y X Y‖ ≤ 4 := by
  have hh := norm_add_le (link (1 : Op ι)) (x • link X)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hx.pos,unit_norm (link_unit hX),
    unit_norm (link_unit (unitary _).one_mem)] at hh
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hy.pos,unit_norm (link_unit hY)]
  linarith [hx.2,hy.2]

theorem generator_norm (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) : ‖generator x y κ X Y‖ ≤ 10 := by
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [kinetic_norm hx hy hX hY,
    mul_le_mul hk (mass_norm hX hY) (norm_nonneg _) zero_le_one]

theorem square_distance (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    ‖(generator x y κ X Y)^2 - (generator x y 0 X Y)^2‖ ≤ 84*|κ| := by
  let A := generator x y κ X Y
  let B := generator x y 0 X Y
  have ha : ‖A‖ ≤ 10 := generator_norm hx hy hk hX hY
  have hb : ‖B‖ ≤ 4 := by simpa [B,generator] using kinetic_norm hx hy hX hY
  have hd : ‖A-B‖ ≤ |κ| * 6 := by
    simp only [A,B,generator,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mass_norm hX hY) (abs_nonneg _)
  rw [show A^2-B^2 = A*(A-B)+(A-B)*B by noncomm_ring]
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) ?_
  calc
    _ ≤ 10*(|κ| *6) + |κ| *6*4 := by gcongr
    _ = _ := by ring

end Bounds

end Matter
end Kitaev
