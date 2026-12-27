module

public import Chiral.Fibres
public import Chiral.Symbol
public import Chiral.MatrixRoot

/-!
# Fourier diagonalization of the square of the full chiral generator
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


open Grid LocalMoment

omit [Fintype ι] in
theorem fibres_link (a : ι → ℂ) : link (diagonal a) = fibres (fun i => bondSymbol (a i)) := by
  simp [fibres,link,bondSymbol,← diagonal_smul,star_eq_conjTranspose,diagonal_conjTranspose]

theorem generator_diag (x y κ : ℝ) (a b : ι → ℂ) :
    generator x y κ (diagonal a) (diagonal b) =
      fibres (fun i => symbol x y κ (a i) (b i)) := by
  have h : link (1 : Op ι) = fibres (fun i => bondSymbol 1) := by
    simpa only [diagonal_one] using fibres_link (fun _ : ι => (1:ℂ))
  simp only [← generator_symbol, fibres_add,fibres_smul,fibres_current,
    generator,kinetic,massOp,h,fibres_link]

omit [Fintype ι] in
theorem fibres_rd (d : ι → ℝ) :
    fibres (fun i => d i • (1 : Op (Fin 2))) = twice (rd d) := by
  simp [fibres,twice,rd,Complex.real_smul]

theorem scaled_diag (x y κ : ℝ) (a b : ι → ℂ) :
    scaled x y κ (diagonal a) (diagonal b) =
      twice (rd (fun i => reduced x y κ (a i) (b i))) := by
  rw [scaled,generator_diag,← fibres_pow,← fibres_smul]
  simp only [symbol_square,smul_smul,reduced,fibres_rd]

theorem twice_dress (U A : Op ι) :
    dress (twice U) (twice A) = twice (dress U A) := by
  simp [twice,dress,star_eq_conjTranspose,fromBlocks_multiply,fromBlocks_conjTranspose]

theorem twice_pow (A : Op ι) (n : ℕ) : (twice A)^n = twice (A^n) := by
  induction n with
  | zero => simp [twice,fromBlocks_one]
  | succ n ih => rw [pow_succ,ih,pow_succ]; simp [twice,fromBlocks_multiply]

theorem flat_scaled {U : Op ι} (hu : U ∈ unitary (Op ι)) (x y κ : ℝ) (a b : ι → ℂ) :
    scaled x y κ (dress U (diagonal a)) (dress U (diagonal b)) =
      twice (dress U (rd (fun i => reduced x y κ (a i) (b i)))) := by
  rw [← twice_dress,← scaled_diag,scaled,scaled,generator_dress hu,sq,sq,
    dress_smul,dress_mul (twice_unit hu)]

section Torus
variable {L : ℕ} [NeZero L]

def translate (e : Cell L) (z : ℂ) := z • signedShift e (fun _ => false)

theorem translate_basis (e : Cell L) (z : ℂ) :
    translate e z = dress (Grid.basis L) (diagonal fun i => z * wave e i) := by
  have hh : translate e z * Grid.basis L = Grid.basis L * diagonal (fun i => z * wave e i) := by
    ext i j
    rw [translate,Matrix.smul_mul,Matrix.smul_apply,shift_left,mul_diagonal]
    simp [sg,Grid.basis,wave_add]
    ring
  rw [dress,← hh,mul_assoc,basis_unit.2,mul_one]

def refSq (L : ℕ) [NeZero L] (x y κ : ℝ) (z w : ℂ) (i : Cell L) :=
  reduced x y κ (z*root i.1) (w*root i.2)

def refMat (L : ℕ) [NeZero L] (x y κ : ℝ) (z w : ℂ) :=
  scaled x y κ (translate (ex : Cell L) z) (translate ey w)

theorem ref_diag (L : ℕ) [NeZero L] (x y κ : ℝ) (z w : ℂ) :
    refMat L x y κ z w = twice (dress (Grid.basis L) (rd (refSq L x y κ z w))) := by
  rw [refMat,translate_basis,translate_basis,flat_scaled basis_unit]
  simp [wave,ex,ey]
  rfl

theorem ref_moment (x y κ : ℝ) (z w : ℂ) (i : Cell L ⊕ Cell L) (n : ℕ) :
    atD ((refMat L x y κ z w)^n) i =
      ∑ j, ((L:ℝ)^2)⁻¹ * (refSq L x y κ z w j)^n := by
  rw [ref_diag, twice_pow,dress_pow basis_unit]
  have he (r : Cell L) : atD
      (dress (Grid.basis L) (rd (fun j => (refSq L x y κ z w j)^n))) r =
      ∑ j, ((L:ℝ)^2)⁻¹ * (refSq L x y κ z w j)^n := by
    rw [atD_dressed]
    simp [Grid.basis,inv_pow]
  cases i with
  | inl r => exact he r
  | inr r => exact he r

theorem refSq_nn (x y κ : ℝ) (z w : ℂ) (i : Cell L) : 0 ≤ refSq L x y κ z w i := by
  unfold refSq reduced deltaSq
  positivity

def refMean (L : ℕ) [NeZero L] (x y κ : ℝ) (z w : ℂ) :=
  absSum (refSq L x y κ z w) (fun _ => ((L:ℝ)^2)⁻¹)

theorem ref_at (x y κ : ℝ) (z w : ℂ) (i : Cell L ⊕ Cell L) :
    atD (CFC.sqrt (refMat L x y κ z w)) i = refMean L x y κ z w := by
  let A := dress (Grid.basis L) (rd (refSq L x y κ z w))
  have hn : 0 ≤ A := dress_nonneg _ (rd_pos (refSq_nn _ _ _ _ _))
  have he : CFC.sqrt (twice A) = twice (CFC.sqrt A) := by
    apply CFC.sqrt_unique
    · simp [twice,fromBlocks_multiply,CFC.sqrt_mul_sqrt_self A hn]
    obtain ⟨V,hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.sqrt_nonneg A)
    rw [hv]
    simpa [twice,star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply] using
      star_mul_self_nonneg (twice V)
  have hh (r : Cell L) : atD (CFC.sqrt A) r = refMean L x y κ z w := by
    unfold A
    rw [dress_sqrt basis_unit (refSq_nn _ _ _ _ _),atD_dressed]
    simp [Grid.basis,inv_pow,refMean,absSum]
  rw [ref_diag,he]
  cases i with
  | inl r => exact hh r
  | inr r => exact hh r

theorem local_comparison {A : Op ι} (ha : 0 ≤ A) (i : ι)
    {x y κ : ℝ} {z w : ℂ} {k : ℕ}
    (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hL : 2^(k+1) ≤ L) (j : Cell L ⊕ Cell L)
    (h : ∀ n : ℕ, n < 2^(k+2) → atD (A^n) i = atD ((refMat L x y κ z w)^n) j) :
    |atD (CFC.sqrt A) i - refMean L x y κ z w| ≤ diracCost / ((2:ℝ)^k)^3 := by
  obtain ⟨v,a,hv,ha',hp,he⟩ := spectral_measure ha i
  have hb (q : Cell L) := reduced_bounds hx hy hk (z := z * root q.1)
    (w := w * root q.2) (by simp [hz]) (by simp [hw])
  rw [he]
  refine local_bound (t := refSq L x y κ z w) hx hy hz hw
    (fun q => (hb q).1) (fun q => (hb q).2) hv ha' hL ?_
  intro n hn
  rw [← hp,h n hn,ref_moment]

end Torus

end Matter
end Kitaev
