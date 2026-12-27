module

public import Chiral.SeamEnergy

/-!
# The physical signed arm is exactly a one-entry change of the hopping
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid Paths FluxBound Majorana Wick Coupled Patch Matter
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L] {g : Gauge L}

def cut (g : Gauge L) (p q : Cell L) := dress (seams g) (reflectAt (hop L) p q)

theorem shifted_real (hl : Even L) (hg : nflux g = 0) (hp : periodic g) :
    star (dress (seams g) (hop L)) = (dress (seams g) (hop L))ᵀ := by
  rw [seams_hop hl hg hp,star_add,star_add,star_one,shift_real,shift_real,
    transpose_add,transpose_add,transpose_one]

theorem point_seam (hp : periodic g) (p q : Cell L) :
    dress (seams g) (single p q 2) = single p q (phaseFix g p * phaseFix g q * 2) := by
  ext r s
  rw [seams_entry hp]
  simp only [single_apply]
  split_ifs <;> simp_all

theorem cut_real (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (p q : Cell L) :
    star (cut g p q) = (cut g p q)ᵀ := by
  rw [cut,reflectAt,dress_sub,star_sub,transpose_sub,shifted_real hl hg hp,point_seam hp]
  congr 1
  ext i j
  rw [Matrix.star_apply,transpose_apply,single_apply]
  split <;> simp only [star_mul,star_ofNat,phase_star hp,star_zero]
  ring

theorem cut_form (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (p q : Cell L) :
    form leg (Matter.link (cut g p q)) =
      form leg (matrix g 1 1 0) +
        (2:ℂ) • ((phaseFix g p * phaseFix g q) • (segment p q * az q)) := by
  rw [matrix_hop hl hg hp,form_link (cut_real hl hg hp p q),form_link (shifted_real hl hg hp),
    cut,reflectAt,dress_sub,point_seam hp]
  have he : (∑ i, ∑ j, (single p q (phaseFix g p * phaseFix g q * 2) : Op (Cell L)) i j •
      (segment i j * az j)) = (2:ℂ) • ((phaseFix g p * phaseFix g q) • (segment p q * az q)) := by
    simp [single_apply,ite_smul,ite_and,smul_smul,mul_comm]
  simp only [Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib,he]
  abel

theorem price_form (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (i : Site L) (a : Axis) :
    price (Wick.kinetic g) (linkAt (rails g) i) a =
      form leg (Matter.link (cut g (foot i a) (foot i a+offset L a))) -
        loopEnergy g 1 1 0 • (1:Obs L) := by
  rw [price,kinetic_eq hl hg hp,link_foot (rail_legs hp),rail_product hp,cut_form hl hg hp]
  abel

theorem price_lower (hL : 29 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (i : Site L) (a : Axis) :
    (21904/100000:ℝ) • (1:Obs L) ≤ price (Wick.kinetic g) (linkAt (rails g) i) a := by
  let p := foot i a
  let q := p + offset L a
  have he := (Paths.legs L).vacuum_bound (Matter.link_star _) (skew_link (cut_real hl hg hp p q))
  rw [floor_link] at he
  rw [price_form hl hg hp,le_sub_iff_add_le,← add_smul]
  refine le_trans ?_ he
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [periodic_energy hl hg hp,cut,singular_unit (seams_unit hp)]
  unfold q
  linarith only [one_flip hL p a]

end Defect
end Kitaev
