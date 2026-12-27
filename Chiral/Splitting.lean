module

public import Chiral.ExpMoment
public import Chiral.Errors
public import Chiral.Mass

/-!
# Exponential splitting of the flat vacuum energies at fixed nonzero mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


open Real Grid LocalMoment

def Flat (u v : Cell L → Bool) := ∀ r, bad u v r = 0

def rate (x y κ : ℝ) := (bulkGap x y κ / 32)^2 / 32

def width (x y κ : ℝ) (L : ℕ) := 16 * exp (-(rate x y κ * L))

variable {x y κ : ℝ} {z w : ℂ} {u v : Cell L → Bool}

theorem flat_iff (u v : Cell L → Bool) :
    Flat u v ↔ negativeFaces u v = 0 := by
  rw [← Nat.cast_eq_zero (R := ℝ),← bad_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ => bad_nonneg u v r)]
  simp [Flat]

theorem rate_pos (hx : Near x) (hy : Near y) (hk : κ ≠ 0) : 0 < rate x y κ :=
  div_pos (sq_pos_of_pos (div_pos (gap_positive hx hy hk) (by norm_num))) (by norm_num)

theorem width_pos (x y κ : ℝ) (L : ℕ) : 0 < width x y κ L := by
  unfold width; positivity

theorem ref_lower (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hz : ‖z‖ = 1)
    (hw : ‖w‖ = 1) (i : Cell L) :
    (bulkGap x y κ / 32)^2 ≤ refSq L x y κ z w i := by
  have hh : (z*root i.1,w*root i.2) ∈ torus :=
    ⟨by simp [hz],by simp [hw]⟩
  have hg := pow_le_pow_left₀ (gap_positive hx hy hk).le (gap_le hh x y κ) 2
  dsimp only at hg
  rw [mul_pow,delta_sq] at hg
  unfold refSq reduced deltaSq
  linarith only [hg]

theorem flat_moments (hu : Flat u v) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (x y κ : ℝ) (c : Point L) (n : ℕ) (hn : n < 2*(L/32)+1) :
    atD ((scaled x y κ (z • signedShift ex u) (w • signedShift ey v))^n) c =
      ∑ j, ((L:ℝ)^2)⁻¹ * (refSq L x y κ 1 1 j)^n := by
  let r := 8*(L/32)
  have hL : 2*r < L := by unfold r; have := Nat.pos_of_ne_zero (NeZero.ne L); omega
  have hc : Clean u v (cell c) r := fun _ _ _ _ => hu _
  have he : Clear (ratioField (twisted z u) (twisted 1 (blank L)))
      (ratioField (twisted w v) (twisted 1 (blank L))) (base (cell c) r) (2*r) := by
    intro i j hi hj
    have h := hc i j hi hj
    simp only [bad,ite_eq_left_iff,one_ne_zero,imp_false,not_not] at h
    have ht (a : Cell L → Bool) (ζ : ℂ) (q : Cell L) :
        ratioField (twisted ζ a) (twisted 1 (blank L)) q = sg (a q) * star ζ := by
      simp [ratioField,twisted,blank,sg]
      split <;> simp
    rw [FlatAt,ht,ht,ht,ht,mul_mul_mul_comm,mul_mul_mul_comm (sg _) (star w),
      sg_mul,sg_mul,h,mul_comm (star z)]
  have hh := transported_power hL (twisted_unit hz u) (twisted_unit hw v)
    (twisted_unit norm_one (blank L)) (twisted_unit norm_one (blank L)) x y κ c he n
    (by unfold r; omega)
  unfold twisted at hh
  simp only [move_signed] at hh
  rw [← ref_moment _ _ _ _ _ c n, atD,atD,hh]
  rfl

theorem flat_site (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hk' : |κ| ≤ 1)
    (hL : 32 ≤ L) (hu : Flat u v) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (c : Point L) :
    |siteValue x y κ z w u v c - siteValue x y κ 1 1 (blank L) (blank L) c| ≤
      width x y κ L := by
  obtain ⟨e,a,he,ha,hp,hr⟩ := spectral_measure (scaled_pos
    (z • signedShift ex u) (w • signedShift ey v) x y κ) c
  have hm : Matches e a (refSq L x y κ 1 1) (fun _ => ((L:ℝ)^2)⁻¹) (2*(L/32)+1) :=
    fun n hn => (hp n).symm.trans (flat_moments hu hz hw x y κ c n hn)
  have hw' : ∑ _ : Cell L, ((L:ℝ)^2)⁻¹ = 1 := by
    simp only [Cell,Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,
      nsmul_eq_mul,← sq,Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 (show (L:ℝ) ≠ 0 by exact_mod_cast (NeZero.ne L)))
  have hh (i : Cell L) : refSq L x y κ 1 1 i ≤ 1 :=
    (reduced_bounds hx hy hk' (z := 1 * root i.1) (w := 1 * root i.2)
      (by simp) (by simp)).2
  have h := matches_exp (show 0 < L/32 by omega) hm he (sq_nonneg _)
    (ref_lower hx hy hk norm_one norm_one) hh ha (fun _ => by positivity) hw'
  have hc : (L:ℝ) / 32 ≤ 2*(((L/32:ℕ) : ℝ)) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show L ≤ 2*(L/32)*32 by omega)
  have hle : rate x y κ * L ≤ (bulkGap x y κ / 32)^2 * (2*((L/32:ℕ) : ℝ)) := by
    unfold rate
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  have hs := le_trans h (exp_le_exp.mpr (neg_le_neg hle))
  change |absSum e a - refMean L x y κ 1 1| ≤ _ at hs
  rw [← hr,← ref_at _ _ _ _ _ c,refMat,Matter.translate,Matter.translate,site_scaled,site_scaled,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16⁻¹)] at hs
  unfold blank width
  linarith only [hs]

theorem flat_splitting (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hk' : |κ| ≤ 1)
    (hL : 32 ≤ L) (hu : Flat u v) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |vac x y κ z w u v - vac x y κ 1 1 (blank L) (blank L)| ≤
      (L:ℝ)^2 * width x y κ L := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun c _ => flat_site hx hy hk hk' hL hu hz hw c
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [Finset.sum_sub_distrib,sum_site,sum_site,← mul_sub,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  simp only [Point,Cell,Fintype.card_sum,Fintype.card_prod,ZMod.card,Nat.cast_add,Nat.cast_mul] at hh
  linarith only [hh]

end Patch
end Kitaev
