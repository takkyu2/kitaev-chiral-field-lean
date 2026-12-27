module

public import Chiral.SpinMatter
public import Chiral.Holonomy
public import Chiral.Bundle
public import Chiral.Crossing

/-!
# The real rank-one orbital and the periodic sign reversal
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

instance (g : Gauge L) : Decidable (periodic g) := by unfold periodic; infer_instance

def marked (g : Gauge L) (i : Cell L) : ℝ := if periodic g ∧ i = 0 then 1 else 0

def mode (g : Gauge L) := dress (orbital g) (rd (marked g))

theorem marked_cross (hl : Even L) (i : Cell L) :
    (eigenphase g false i.1 = -1 ∧ eigenphase g true i.2 = -1) ↔ periodic g ∧ i = 0 := by
  simp only [eigenphase_cross hl,periodic,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  tauto

theorem orbital_real (hp : periodic g) (i : Cell L) :
    star (orbital g i 0) = orbital g i 0 := by
  have he (b : Bool) (r : Cell L) : conj (route g b r) = route g b r := by
    have hw : wind g b = 1 := by cases b; exact hp.1; exact hp.2
    rw [route,twist,ite_eq_left hw,map_mul,map_neg,map_one]
    exact congrArg ((-1:ℂ) * ·) (sg_star _)
  simp [orbital,basis,wave,gaugePhase,Patch.path,he]

theorem mode_entry (i j : Cell L) :
    mode g i j = if periodic g then orbital g i 0 * star (orbital g j 0) else 0 := by
  rw [mode,dress,Matrix.mul_apply]
  simp only [mul_diagonal,rd,marked,Matrix.star_apply]
  rw [Finset.sum_eq_single (0:Cell L)]
  · by_cases hp : periodic g <;> simp [hp]
  · intro i _ hn
    simp [hn]
  · simp

theorem mode_real (g : Gauge L) : star (mode g) = (mode g)ᵀ := by
  ext i j
  rw [Matrix.star_apply,Matrix.transpose_apply,mode_entry]
  split
  next hp => rw [star_mul,star_star,orbital_real hp,orbital_real hp,mul_comm]
  rw [star_zero]

theorem mode_star (g : Gauge L) : star (mode g) = mode g := by
  rw [mode,dress_star,rd_star]

theorem mode_sq (g : Gauge L) : mode g * mode g = mode g := by
  have he : (fun i => marked g i * marked g i) = marked g := by
    funext i
    unfold marked
    split <;> simp
  rw [mode,← dress_mul (orbital_unit _),rd_mul,he]

theorem mode_trace (hp : periodic g) : tr (twice (mode g)) = 2 := by
  rw [twice,block_trace,mode,tr_dress (orbital_unit _),tr_rd]
  simp [marked,hp,one_add_one_eq_two]

theorem mode_form (hp : periodic g) : form leg (twice (mode g)) = 1 := by
  have ha : star (twice (mode g)) = twice (mode g) := by
    simp only [twice,star_eq_conjTranspose,fromBlocks_conjTranspose,conjTranspose_zero,
      show (mode g)ᴴ = mode g from mode_star _]
  have ht : (twice (mode g))ᵀ = twice (mode g) := by
    simp only [twice,fromBlocks_transpose,transpose_zero,← mode_real,mode_star]
  rw [(legs L).real_sym ha ht,mode_trace hp]
  norm_num

theorem mode_link (g : Gauge L) :
    Matter.link (mode g) = bundle (orbital g) (fun i => marked g i • bondSymbol 1) := by
  rw [mode,link_dress,rd,fibres_link]
  unfold bundle
  congr 2
  funext i
  unfold marked
  split <;> simp [bondSymbol]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def sheet (g : Gauge L) (x y κ : ℝ) (i : Cell L) :=
  symbol x y κ (eigenphase g false i.1) (eigenphase g true i.2)

def bandHalf (g : Gauge L) (x y κ : ℝ) (i : Cell L) :=
  delta x y κ (eigenphase g false i.1) (eigenphase g true i.2)

theorem sheet_pair (g : Gauge L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    Paired (sheet g x y κ) (bandHalf g x y κ) where
  herm _ := symbol_star _ _ _ _ _
  sq i := by
    rw [sheet,← sq,symbol_square,bandHalf,delta_sq]
    rfl
  pos i := by
    have he := gap_le (p := (eigenphase g false i.1,eigenphase g true i.2))
      ⟨eigenphase_unit _ _ _,eigenphase_unit _ _ _⟩ x y κ
    change bulkGap x y κ ≤ 2 * bandHalf g x y κ i at he
    linarith only [he,gap_positive hx hy hk]

theorem matrix_bundle (hl : Even L) (hg : nflux g = 0) (x y κ : ℝ) :
    matrix g x y κ = bundle (orbital g) (sheet g x y κ) := by
  rw [matrix,orbital_x hl hg,orbital_y hl hg,generator_dress (orbital_unit _),generator_diag]
  rfl

theorem matrix_unit (hl : Even L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) : IsUnit (matrix g x y κ) := by
  rw [matrix_bundle hl hg]
  exact (sheet_pair g hx hy hk).unit (orbital_unit _)

theorem matrix_lower (hl : Even L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    (bulkGap x y κ / 2) • (1 : Op (Pin L)) ≤ magnitude (matrix g x y κ) := by
  rw [matrix_bundle hl hg]
  apply (sheet_pair g hx hy hk).lower (orbital_unit _)
  intro i
  have he := gap_le (p := (eigenphase g false i.1,eigenphase g true i.2))
      ⟨eigenphase_unit _ _ _,eigenphase_unit _ _ _⟩ x y κ
  change bulkGap x y κ ≤ 2 * bandHalf g x y κ i at he
  linarith

end Paths
end Kitaev
