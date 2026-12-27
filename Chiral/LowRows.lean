module

public import Chiral.SliceHigh
public import Chiral.LowDivision
public import Chiral.Excitation

/-!
# The positive-frequency rows kill every low energy column
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

variable {t r : ℝ}

theorem lower_action (hc : Legs C) (hs : Gᵀ = -G) (c : Chart G) (i : n) :
    row C (star c.U) i * form C G - form (star C) G * row C (star c.U) i =
      (2*c.v i) • row C (star c.U) i := by
  have he : star c.U * G = rd c.v * star c.U := by
    conv_lhs => rhs; rw [c.eq]
    rw [dress,← mul_assoc,← mul_assoc,c.ok.1,one_mul]
  have hd : row C (rd c.v * star c.U) i = c.v i • row C (star c.U) i := by
    simp only [Majorana.row,rd,diagonal_mul,mul_smul,Finset.smul_sum,Complex.coe_smul]
  rw [hc.row_move,hs,sub_neg_eq_add,← two_smul ℝ,Matrix.mul_smul,row_scale,he,hd,smul_smul]

theorem lower_zero (hc : Legs C) (hg : star G = G) (hs : Gᵀ = -G) (c : Chart G) (i : n)
    (hi : t < c.v i) : Kills (form C G) (floorEnergy G+2*t) (row C (star c.U) i) := by
  intro v r hr hv
  by_contra hn
  have he := congrArg (fun A : Op d => A *ᵥ v) (lower_action hc hs c i)
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,Matrix.smul_mulVec] at he
  have hh := sub_nonneg.mpr (hc.dual.vacuum_bound hg hs)
  have hl : 0 ≤ r - 2*c.v i - floorEnergy G := by
    apply eigen_nonneg hh hn
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,sub_smul,sub_smul]
    exact congrArg (· - _) (eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp he).symm)
  linarith

theorem low_rows (hc : Legs C) (hg : star G = G) (hs : Gᵀ = -G) (c : Chart G)
    (ht : 0 < t) (i : n) :
    Kills (form C G) (floorEnergy G+2*t) (row C (c.eval (Shell.mask t)) i) := by
  intro v r hr hv
  have hh (j : n) : row C (rd (fun l => Shell.mask t (c.v l)) * star c.U) j *ᵥ v = 0 := by
    have hd : row C (rd (fun l => Shell.mask t (c.v l)) * star c.U) j =
        Shell.mask t (c.v j) • row C (star c.U) j := by
      simp only [Majorana.row,rd,diagonal_mul,mul_smul,Finset.smul_sum,Complex.coe_smul]
    rw [hd,Matrix.smul_mulVec]
    rcases le_or_gt (c.v j) t with hi|hi
    · rw [mask_zero ht hi,zero_smul]
    rw [lower_zero hc hg hs c j hi _ _ hr hv,smul_zero]
  rw [Chart.eval,dress,mul_assoc,row_mul,Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec,hh,smul_zero,Finset.sum_const_zero]

variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ} {P : Obs L}

theorem empty_below (hL : 2 ≤ L) (ht : 0 < t) (hz : sector g * P = P)
    (hr : r ≤ loopEnergy g x y κ + 4*t)
    (hp : exactH L x y κ * P = r • P) :
    EmptyRows leg (Shell.high g x y κ t) P := by
  have ha : form leg (matrix g x y κ) * P = r • P := by
    rw [← hp,← hz,← mul_assoc,form_exact hL,mul_assoc]
  exact fun i => (low_rows (legs L) (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (chart (matrix_star _ _ _ _)) (by positivity : 0 < 2*t) i).mul
      (hr.trans_eq (by unfold loopEnergy; ring)) ha

end Soft
end Kitaev
