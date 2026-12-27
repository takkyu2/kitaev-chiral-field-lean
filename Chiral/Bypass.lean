module

public import Chiral.Mode

/-!
# A continuous gapped path with one corrected Fourier mode
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Grid Bloch Matter
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ t : ℝ}

def fixedSheet (g : Gauge L) (x y κ : ℝ) (i : Cell L) :=
  if periodic g ∧ i = 0 then bondSymbol 1 else sheet g x y κ i

def fixedHalf (g : Gauge L) (x y κ : ℝ) (i : Cell L) :=
  if periodic g ∧ i = 0 then 1 else bandHalf g x y κ i

def corrected (g : Gauge L) (x y κ : ℝ) :=
  matrix g x y κ + (x+y) • Matter.link (mode g)

theorem fixed_sheet (hl : Even L) (g : Gauge L) (x y κ : ℝ) (i : Cell L) :
    fixedSheet g x y κ i =
      sheet g x y κ i + (x+y) • (marked g i • bondSymbol 1) := by
  rw [fixedSheet,marked]
  split
  next h =>
    obtain ⟨hz,hw⟩ := (marked_cross hl i).mpr h
    rw [sheet,hz,hw,corner_symbol,one_smul,← add_smul,show 1-x-y+(x+y)=1 by ring,one_smul]
  simp

theorem corrected_bundle (hl : Even L) (hg : nflux g = 0) (x y κ : ℝ) :
    corrected g x y κ = bundle (orbital g) (fixedSheet g x y κ) := by
  rw [corrected,matrix_bundle hl hg,mode_link,← bundle_smul,← bundle_add]
  exact congrArg _ (funext (fixed_sheet hl g x y κ)).symm

theorem bond_star : star (bondSymbol 1) = bondSymbol 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bondSymbol]

theorem bond_sq : bondSymbol 1 * bondSymbol 1 = 1 := by
  rw [bond_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem fixed_pair (hl : Even L) (g : Gauge L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Paired (fixedSheet g (t*x) (t*y) (t*κ)) (fixedHalf g (t*x) (t*y) (t*κ)) where
  herm i := by
    rw [fixedSheet]
    split
    · exact bond_star
    exact symbol_star _ _ _ _ _
  sq i := by
    rw [fixedSheet,fixedHalf]
    split
    · rw [bond_sq,one_pow,one_smul]
    rw [sheet,← sq,symbol_square,bandHalf,delta_sq]
    rfl
  pos i := by
    rw [fixedHalf]
    split
    · exact one_pos
    next hn =>
      apply lt_of_le_of_ne (delta_nn _ _ _ _ _)
      intro he
      have he' := only_crossing hx hy hk ht (eigenphase_unit _ _ _) (eigenphase_unit _ _ _) he.symm
      exact hn ((marked_cross hl i).mp ⟨he'.1,he'.2.1⟩)

theorem corrected_unit (hl : Even L) (hg : nflux g = 0) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (ht : t ∈ Set.Icc (0:ℝ) 1) : IsUnit (corrected g (t*x) (t*y) (t*κ)) := by
  rw [corrected_bundle hl hg]
  exact (fixed_pair hl g hx hy hk ht).unit (orbital_unit g)

theorem matrix_star (g : Gauge L) (x y κ : ℝ) : star (matrix g x y κ) = matrix g x y κ :=
  generator_star _ _ _ _ _

theorem matrix_skew (g : Gauge L) (x y κ : ℝ) : (matrix g x y κ)ᵀ = -matrix g x y κ :=
  skew_generator (shift_real _ _) (shift_real _ _) _ _ _

theorem corrected_star (g : Gauge L) (x y κ : ℝ) :
    star (corrected g x y κ) = corrected g x y κ := by
  rw [corrected,star_add,matrix_star,star_smul,star_trivial,Matter.link_star]

theorem corrected_skew (g : Gauge L) (x y κ : ℝ) :
    (corrected g x y κ)ᵀ = -corrected g x y κ := by
  rw [corrected,transpose_add,matrix_skew,Matrix.transpose_smul,skew_link (mode_real _),
    smul_neg,neg_add]

theorem corrected_start (g : Gauge L) : corrected g 0 0 0 = Matter.link 1 := by
  simp [corrected,matrix,generator,kinetic]

theorem corrected_same (hn : ¬periodic g) (x y κ : ℝ) :
    corrected g x y κ = matrix g x y κ := by
  have he : mode g = 0 := by ext i j; simp [mode_entry,hn]
  rw [corrected,he]
  have hh : Matter.link (0:Op (Cell L)) = 0 := by simp [Matter.link]
  rw [hh,smul_zero,add_zero]

theorem corrected_cont (g : Gauge L) (x y κ : ℝ) :
    Continuous (fun t : ℝ => corrected g (t*x) (t*y) (t*κ)) := by
  unfold corrected matrix generator kinetic
  fun_prop

end Paths
end Kitaev
