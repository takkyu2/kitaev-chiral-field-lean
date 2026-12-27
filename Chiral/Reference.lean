module

public import Chiral.Reversal
public import Chiral.Clamp

/-!
# Reference parity in every physical flat sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Bloch
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ}

theorem face_sector (hL : 2 ≤ L) (hg : nflux g = 0) (i : Cell L) :
    W i * sector g = sector g := by
  have h : mismatch i g = 0 :=
    (Patch.flat_iff (fun r => g (r,false)) (fun r => g (r,true))).mpr hg i
  have he : reject (W i) * sector g = 0 := by
    rw [← pot_face hL,sector,pot_proj,h,zero_smul]
  have hv := congrArg (· * sector g) (double_reject (W i))
  rw [add_mul,he,zero_add,sub_mul,one_mul] at hv
  exact (sub_eq_zero.mp hv.symm).symm

theorem flat_sector (hL : 2 ≤ L) (hg : nflux g = 0) :
    flat L * sector g = sector g := vacuum_fixed fun i _ => face_sector hL hg i

theorem parity_sector (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) :
    parity L * sector g = sector g := by
  rw [parity,cells,← faces_physical hl 0]
  exact word_fixed fun i _ => face_sector hL hg i

theorem aligned_sector (g : Gauge L) : Commute (aligned L) (sector g) :=
  (vacuum_commute fun i _ => (az_sector i g).symm).symm

theorem code_sector (hL : 2 ≤ L) (hg : nflux g = 0) :
    code L * sector g = aligned L * sector g := by
  rw [code_factor,mul_assoc,flat_sector hL hg]

theorem charged_code (hL : 2 ≤ L) (hg : nflux g ≠ 0) :
    code L * sector g = 0 := by
  have he : F L * sector g = (nflux g:ℝ) • sector g := by
    rw [← pot_F hL,sector,pot_proj]
  have hf : code L * F L = 0 := by
    have hh := congrArg star (F_code L)
    rwa [star_mul,show star (F L) = F L from (F_nonneg L).isSelfAdjoint,
        show star (code L) = code L from (code_proj _).isSelfAdjoint,star_zero] at hh
  have hv := mul_assoc (code L) (F L) (sector g)
  rw [hf,zero_mul,he,Matrix.mul_smul] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_left (by exact_mod_cast hg)

theorem code_comm_sector (hL : 2 ≤ L) (g : Gauge L) : Commute (code L) (sector g) := by
  by_cases hg : nflux g = 0
  · have hc : Commute (flat L) (sector g) :=
      (vacuum_commute fun i _ => (path_sector (W_path hL i) g).symm).symm
    rw [code_factor]
    exact (aligned_sector _).mul_left hc
  have hh := congrArg star (charged_code hL hg)
  rw [star_mul,show star (sector g) = sector g from (sector_proj _).isSelfAdjoint,
    show star (code L) = code L from (code_proj _).isSelfAdjoint,star_zero] at hh
  exact (charged_code hL hg).trans hh.symm

theorem Q_sector (g : Gauge L) : Commute (Q L) (sector g) :=
  Commute.sum_left _ _ _ fun i _ => (accept_commute (az_sector i g).symm.neg_right).symm

theorem reference_two (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) :
    TwoGap (code L * sector g) (clamp (sector g) (Q L)) := by
  have hz := sector_proj g
  have he := code_comm_sector hL g
  have hh : sector g * (code L * sector g) = code L * sector g :=
    (mul_assoc _ _ _).symm.trans (restrict_eq hz he)
  refine ⟨(code_proj _).mul hz he,?_,?_⟩
  · rw [clamp,add_mul,mul_assoc,hh,Matrix.smul_mul,sub_mul,one_mul,hh,sub_self,
      smul_zero,add_zero,← mul_assoc,Q_code,zero_mul]
  have hd := (dimer_checks L).even_bound (cells L)
  change (1-aligned L) + (1-aligned L) ≤ count (cells L) az + reject (parity L) at hd
  rw [← two_smul ℝ,cells,count_univ] at hd
  have ht := compress_mono hd (sector_herm g)
  change sector g * ((2:ℝ) • (1-aligned L)) * sector g ≤
    sector g * (Q L + reject (parity L)) * sector g at ht
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_sub,mul_one,sub_mul,hz.isIdempotentElem.eq,
    restrict_eq hz (aligned_sector g),← code_sector hL hg,mul_add,add_mul,
    restrict_eq hz (Q_sector _),mul_assoc,reject_fixed (parity_sector hL hl hg),mul_zero,
    add_zero] at ht
  rw [clamp,show (1:Obs L)-code L*sector g = (sector g-code L*sector g)+(1-sector g) by abel,
    smul_add]
  exact add_le_add ht le_rfl

theorem transported_polar (hl : Even L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Polar (occupation (corrected g (t*x) (t*y) (t*κ))) :=
  occupation_polar (corrected_star _ _ _ _) (corrected_skew _ _ _ _)
    (corrected_unit hl hg hx hy hk ht)

theorem transported_two (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    ∃ P, TwoGap P (clamp (sector g) (transportCount g x y κ)) ∧
      P.rank = (code L * sector g).rank := by
  let M (t : ℝ) := clamp (sector g) (transportCount g (t*x) (t*y) (t*κ))
  have hc : ContinuousOn M (Set.Icc 0 1) := by
    have hm := (corrected_cont g x y κ).continuousOn (s := Set.Icc 0 1)
    have hp := occupation_cont hm fun t ht =>
      mag_unit (corrected_star _ _ _ _) (corrected_unit hl hg hx hy hk ht)
    have he := (form (leg (L := L))).continuous_of_finiteDimensional.comp_continuousOn hp
    exact (he.mul (continuousOn_const (c := sector g))).add
      (continuousOn_const (c := (2:ℝ) • (1-sector g)))
  have hh : ∀ t ∈ Set.Icc (0:ℝ) 1, (M t).IsHermitian :=
    fun _ ht => clamp_herm (sector_proj g) ((transported_polar hl hg hx hy hk ht).herm _)
      (form_sector _ _)
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 1, Discrete (M t) :=
    fun _ ht => clamp_discrete (sector_proj g) (form_sector _ _)
      ((transported_polar hl hg hx hy hk ht).discrete (legs L))
  have hi : M 0 = clamp (sector g) (Q L) := by
    have he : Matter.link (1:Op (Cell L)) * Matter.link 1 = 1 := by
      rw [Matter.link_product,star_one,mul_one,fromBlocks_one]
    simp only [M,transportCount,zero_mul,corrected_start,occupation_start
      (Matter.link_star _) he,dimer_polar]
  have ha : TwoGap (code L * sector g) (M 0) := hi.symm ▸ reference_two hL hl hg
  simpa only [M,one_mul] using ha.transport hc hh hd

theorem periodic_gap (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    sector g ≤ countAt g x y κ * sector g := by
  obtain ⟨P,hP,_⟩ := transported_two hL hl hg hx hy hk
  have ht := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl hg hx hy hk)
  have hb := periodic_count hl hg hp hx hy hk
  exact periodic_excludes (sector_proj g) (form_sector _ _) (ht.discrete (legs L))
    (ht.herm _) hP hb.1 hb.2

theorem nonperiodic_gap (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : ¬periodic g)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    ∃ P, TwoGap P (clamp (sector g) (countAt g x y κ)) ∧
      P.rank = (code L * sector g).rank := by
  simpa only [transportCount,corrected_same hp,countAt] using
    transported_two hL hl hg hx hy hk

end Paths
end Kitaev
