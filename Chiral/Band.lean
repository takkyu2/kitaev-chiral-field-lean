module

public import Chiral.Window

/-!
# Identifying the physical low-energy band and its gap
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Physical
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A P : Op d} {a b m t : ℝ}

theorem Window.scale (h : Window A P a b m) (ht : 0 < t) :
    Window (t • A) P (t*a) (t*b) (t*m) := by
  refine ⟨isHermitian_iff_isSelfAdjoint.mpr (by
    change star _ = _
    rw [star_smul,star_trivial t,show star A = A from h.herm.eq]),h.proj,h.rank,?_,?_,?_⟩
  · change (t • A) * P = P * (t • A)
    rw [Matrix.smul_mul,Matrix.mul_smul,h.comm.eq]
  · rw [mul_smul,mul_smul,← smul_add]
    exact smul_le_smul_of_nonneg_left h.lower ht.le
  rw [Matrix.smul_mul,mul_smul]
  exact smul_le_smul_of_nonneg_left h.upper ht.le

theorem Window.spread (h : Window A P a b m) (hm : 0 ≤ m) :
    E A 3 - E A 1 ≤ b-a := sub_le_sub h.third (h.first hm)

theorem Window.gap (h : Window A P a b m) (hd : 4 ≤ Fintype.card d) :
    m - (b-a) ≤ E A 4 - E A 3 := by linarith only [h.fourth hd,h.third]

theorem Window.in_low (h : Window A P a b m) {v : d → ℂ} {r : ℝ}
    (he : A *ᵥ v = r • v) (hr : r < a+m) : P *ᵥ v = v := by
  let x := (1-P) *ᵥ v
  have hx : (1-P) *ᵥ x = x := by
    unfold x
    rw [mulVec_mulVec,h.proj.one_sub.isIdempotentElem.eq]
  have hv : A *ᵥ x = r • x := by
    unfold x
    rw [mulVec_mulVec,((Commute.one_right _).sub_right h.comm).eq,
      ← mulVec_mulVec,he,Matrix.mulVec_smul]
  have hu := eval_mono h.off x
  rw [eval_scalar hx,eval_compress (isHermitian_iff_isSelfAdjoint.mpr
    h.proj.one_sub.isSelfAdjoint) hx,hv,dotProduct_smul,Complex.smul_re,smul_eq_mul] at hu
  have hz : x = 0 := by
    by_contra hn
    exact hr.not_ge (le_of_mul_le_mul_right hu (mass_pos hn))
  unfold x at hz
  rw [Matrix.sub_mulVec,one_mulVec,sub_eq_zero] at hz
  exact hz.symm

theorem Window.outside (h : Window A P a b m) {v : d → ℂ} {r : ℝ}
    (he : A *ᵥ v = r • v) (hr : b < r) : P *ᵥ v = 0 := by
  let x := P *ᵥ v
  have hx : P *ᵥ x = x := by
    unfold x
    rw [mulVec_mulVec,h.proj.isIdempotentElem.eq]
  have hv : A *ᵥ x = r • x := by
    unfold x
    rw [mulVec_mulVec,h.comm.eq,← mulVec_mulVec,he,Matrix.mulVec_smul]
  have hu := eval_mono h.upper x
  rw [eval_scalar hx,← mulVec_mulVec,hx,hv,dotProduct_smul,Complex.smul_re,smul_eq_mul] at hu
  by_contra hn
  exact hr.not_ge (le_of_mul_le_mul_right hu (mass_pos hn))

theorem Window.band_eq (h : Window A P a b m) (hd : 4 ≤ Fintype.card d)
    (hs : b < a+m) {V : Frame d} (hV : Diagonalizes A V) :
    band V = P := by
  apply frame_ext V
  intro i
  change cut V 3 *ᵥ (V i).ofLp = _
  rw [cut_action]
  split
  next hi =>
    exact (h.in_low (hV.real_action i)
      ((E_mono h.herm (Nat.succ_pos _) hi (by omega)).trans_lt (h.third.trans_lt hs))).symm
  next hi =>
    exact (h.outside (hV.real_action i)
      ((hs.trans_le (h.fourth hd)).trans_le (E_mono h.herm (by decide) (by omega) i.isLt))).symm
end Physical

namespace Paths
open Real Bloch Patch Physical

def threshold (x y κ : ℝ) : ℕ := max (2^246)
  ⌈1728 / ((rate x y κ)^3 * bulkGap x y κ)⌉₊

theorem threshold_size {L : ℕ} {x y κ : ℝ} (hL : threshold x y κ ≤ L) :
    2^246 ≤ L := (le_max_left _ _).trans hL

theorem exp_cut {m c t : ℝ} (hm : 0 < m) (hc : 0 < c) (ht : 0 < t)
    (hl : 1728 / (c^3*m) ≤ t) : 4 * (t^2 * (16 * exp (-(c*t)))) ≤ m := by
  have hh : (c*t/3)^3 ≤ exp (c*t) := by
    have he := Real.add_one_le_exp (c*t/3)
    have hv := pow_le_pow_left₀ (by positivity : 0 ≤ c*t/3)
      (show c*t/3 ≤ exp (c*t/3) by linarith) 3
    rw [← Real.exp_nat_mul] at hv
    norm_num at hv
    rwa [show 3*(c*t/3) = c*t by ring] at hv
  rw [Real.exp_neg,← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ (by positivity)] at hl
  calc
    _ ≤ m * (c*t/3)^3 := by
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hm.le

theorem tolerance_gap {L : ℕ} [NeZero L] {x y κ : ℝ}
    (hL : threshold x y κ ≤ L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    4 * tolerance L x y κ ≤ bulkGap x y κ := by
  apply exp_cut (gap_positive hx hy hk) (rate_pos hx hy hk) (by exact_mod_cast NeZero.pos L)
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hL))

end Paths
end Kitaev
