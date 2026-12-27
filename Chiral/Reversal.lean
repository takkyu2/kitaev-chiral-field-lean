module

public import Chiral.Bypass

/-!
# The index-one obstruction in the periodic sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Grid Bloch Matter
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ}

theorem corner_compare (hl : Even L) (g : Gauge L) (hx : Near x) (hy : Near y)
    (κ : ℝ) (i : Cell L) :
    (fixedHalf g x y κ i)⁻¹ • fixedSheet g x y κ i -
    (bandHalf g x y κ i)⁻¹ • sheet g x y κ i =
      (2:ℝ) • (marked g i • bondSymbol 1) := by
  rw [fixedHalf,fixedSheet,marked]
  split
  next h =>
    obtain ⟨hz,hw⟩ := (marked_cross hl i).mpr h
    have hxy : 0 < x+y-1 := by linarith [hx.1,hy.1]
    rw [sheet,bandHalf,hz,hw,corner_symbol,corner_delta hx hy,
      show 1-x-y = -(x+y-1) by ring,neg_smul,smul_neg,inv_smul_smul₀ hxy.ne',
      inv_one,one_smul,sub_neg_eq_add,two_smul]
  simp

theorem occupation_change (hl : Even L) (hg : nflux g = 0) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) :
    occupation (corrected g x y κ) - occupation (matrix g x y κ) = Matter.link (mode g) := by
  have hh := fixed_pair hl g hx hy hk (Set.right_mem_Icc.mpr zero_le_one)
  simp only [one_mul] at hh
  rw [occupation,occupation,← smul_sub,add_sub_add_left_eq_sub,corrected_bundle hl hg,
    matrix_bundle hl hg,hh.sign (orbital_unit _),(sheet_pair g hx hy hk).sign (orbital_unit _),
    ← bundle_sub]
  simp_rw [corner_compare hl g hx hy κ]
  rw [bundle_smul,inv_smul_smul₀ (by norm_num),mode_link]

theorem mode_square (g : Gauge L) : Matter.link (mode g) * Matter.link (mode g) =
    twice (mode g) := by
  rw [link_product,mode_star,mode_sq]
  rfl

theorem double_mode (g : Gauge L) : IsStarProjection (twice (mode g)) := by
  constructor
  · change _ * _ = _
    simp [twice,fromBlocks_multiply,mode_sq]
  · change star _ = _
    rw [← mode_square,star_mul,link_star]

theorem periodic_rank_two (hp : periodic g) : (twice (mode g)).rank = 2 := by
  have he := mode_trace hp
  rw [tr,trace_projector (double_mode _).isSelfAdjoint (double_mode _).isIdempotentElem.eq,
    Complex.natCast_re] at he
  exact_mod_cast he

end Paths

namespace Majorana
open scoped MatrixOrder
variable {n : Type} [Fintype n] [DecidableEq n] {P Q R : Op n}

theorem flip_commutes (hp : IsStarProjection P) (hq : IsStarProjection Q) (hr : IsStarProjection R)
    (hd : (P-Q)*(P-Q) = R) : Commute P Q := by
  let B := P + Q - 1
  let D := P - Q
  have hb : star B = B := (hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (IsSelfAdjoint.one _)
  have he : star D = D := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  have hs : B * B = 1 - D * D := by
    simp only [B,D,sub_mul,mul_sub,mul_add,add_mul,one_mul,mul_one,hp.isIdempotentElem.eq,
      hq.isIdempotentElem.eq]
    abel
  have hh : B * D = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul,hb,he,mul_assoc,← mul_assoc B,hs,sub_mul (1:Op n),one_mul,mul_sub D,
      show D * (D * D * D) = (D * D)*(D * D) by noncomm_ring,
      show D*D = R from hd,hr.isIdempotentElem.eq,sub_self]
  simp only [B,D,mul_sub,sub_mul,add_mul,one_mul,hp.isIdempotentElem.eq,
    hq.isIdempotentElem.eq] at hh
  change P * Q = Q * P
  apply sub_eq_zero.mp
  rw [← neg_eq_zero,show -(P*Q-Q*P) = P+Q*P-P-(P*Q+Q-Q) by abel]
  exact hh

theorem flip_bounds (hp : IsStarProjection P) (hq : IsStarProjection Q) (hr : IsStarProjection R)
    (hd : (P-Q)*(P-Q) = R) : R ≤ P + Q ∧ P ≤ Q + R := by
  have hc := flip_commutes hp hq hr hd
  have ht : R = P + Q - (P*Q + P*Q) := by
    rw [← hd,sub_mul,mul_sub,mul_sub,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,hc.eq]
    abel
  have hv := (hp.mul hq hc).nonneg
  refine ⟨ht.le.trans (sub_le_self _ (add_nonneg hv hv)),?_⟩
  have hu := (hp.one_sub.mul hq ((Commute.one_left _).sub_left hc)).nonneg
  rw [← sub_nonneg,ht,show Q+(P+Q-(P*Q+P*Q))-P =
    (1-P)*Q+(1-P)*Q by noncomm_ring]
  exact add_nonneg hu hu

end Majorana

namespace Paths
open Majorana FluxBound Grid Bloch Matter
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ}

def countAt (g : Gauge L) (x y κ : ℝ) := form leg (occupation (matrix g x y κ))
def transportCount (g : Gauge L) (x y κ : ℝ) := form leg (occupation (corrected g x y κ))

theorem periodic_count (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    1 ≤ transportCount g x y κ + countAt g x y κ ∧
    transportCount g x y κ ≤ countAt g x y κ + 1 := by
  have hu := corrected_unit hl hg hx hy hk (Set.right_mem_Icc.mpr zero_le_one)
  simp only [one_mul] at hu
  have ha := (occupation_polar (corrected_star _ _ _ _) (corrected_skew _ _ _ _) hu).proj
  have hb := (occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl hg hx hy hk)).proj
  have h := flip_bounds ha hb (double_mode g) (by rw [occupation_change hl hg hx hy hk,mode_square])
  have h₁ := form_mono leg h.1
  have h₂ := form_mono leg h.2
  rw [mode_form hp,map_add] at h₁
  rw [map_add,mode_form hp] at h₂
  exact ⟨h₁,h₂⟩

end Paths
end Kitaev
