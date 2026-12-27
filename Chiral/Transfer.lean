module

public import Chiral.Block
public import Chiral.Pencil

/-!
# Hermitian transfer and the full-frequency circle bound
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FluxBound
open scoped MatrixOrder
open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R Y X : Op ι} {x w : ℝ}

/-- Hermitian doubled transfer matrix, also at small positive frequencies. -/
def transfer (x w : ℝ) (R : Op ι) := fromBlocks (x • R⁻¹) (w • R⁻¹)
  (w • R⁻¹) (x⁻¹ • (R + w^2 • R⁻¹))

theorem transfer_herm (hr : R.IsHermitian) (x w : ℝ) :
    (transfer x w R).IsHermitian := by
  unfold transfer
  apply IsHermitian.fromBlocks
  all_goals simp [IsHermitian,conjTranspose_smul, hr.eq,hr.inv.eq]

def firstBlock (R : Op ι) := fromBlocks R 0 0 (1 : Op ι)
def secondBlock (x : ℝ) : Op (ι ⊕ ι) := fromBlocks (1 : Op ι) 0 0 (x • (1 : Op ι))

theorem transfer_clear (hx : x ≠ 0) (hi : IsUnit R) (w : ℝ) (Y : Op ι) :
    firstBlock R * (transfer x w R + twice Y) * secondBlock x =
      fromBlocks (x • 1 + R*Y) ((x*w) • 1)
        (w • R⁻¹) (R + w^2 • R⁻¹ + x • Y) := by
  simp [firstBlock,secondBlock,transfer,twice,fromBlocks_add,fromBlocks_multiply,
    mul_add,mul_nonsing_inv _ (det_unit hi),
    smul_add,smul_smul,hx]

theorem pen_det_star {p : ℝ} (hp : p ≠ 0) (A : Op ι) :
    (pen p (star A)).det = (pen p A).det := by
  have h (B : Op ι) : pen p B = (p : ℂ) • (1 + (p⁻¹ • star B) * B) := by
    simp [pen,Complex.coe_smul,smul_add,smul_smul,hp]
  rw [h,h,det_smul,det_smul,star_star,det_one_add_mul_comm,Matrix.mul_smul,Matrix.smul_mul]

theorem transfer_complement (hr : R.IsHermitian) (hi : IsUnit R)
    (hy : Y ∈ unitary (Op ι)) (x w : ℝ) :
    (R + w^2 • R⁻¹ + x • Y) * (x • 1 + R*Y) - (x*w) • w • R⁻¹ =
      pen (w^2) (star (R+x • Y)) * Y := by
  have hz : star (R+x • Y) * Y = x • 1 + R*Y := by
    rw [star_add,star_smul,star_trivial x,show star R = R from hr.eq,add_mul,
      Matrix.smul_mul,hy.1,add_comm]
  have he : pen (w^2) (star (R+x • Y)) * Y =
      w^2 • Y + (R + x • Y) * (x • 1 + R*Y) := by
    rw [pen,star_star,add_mul,Matrix.smul_mul,one_mul,mul_assoc,hz]
  rw [he,
    show R + w^2 • R⁻¹ + x • Y = R + x • Y + w^2 • R⁻¹ by abel,
    add_mul, Matrix.smul_mul,mul_add R⁻¹,Matrix.mul_smul,mul_one,
    ← mul_assoc R⁻¹,nonsing_inv_mul _ (det_unit hi),one_mul,smul_add,smul_smul,
    smul_smul,show w^2*x = x*w*w by ring]
  abel

theorem transfer_det (hx : x ≠ 0) (hw : w ≠ 0) (hr : R.IsHermitian) (hi : IsUnit R)
    (hy : Y ∈ unitary (Op ι)) :
    ‖(firstBlock R).det‖ * ‖(transfer x w R + twice Y).det‖ *
      ‖(secondBlock (ι := ι) x).det‖ = ‖(pen (w^2) (R+x • Y)).det‖ := by
  rw [← norm_mul, ← det_mul, ← norm_mul, ← det_mul, transfer_clear hx hi,
    det_off_block (mul_ne_zero hx hw),transfer_complement hr hi hy,
    det_mul, pen_det_star (pow_ne_zero _ hw),norm_mul,norm_det_unitary hy,mul_one]

theorem transfer_unit (hx : x ≠ 0) (hw : w ≠ 0) (hr : R.IsHermitian) (hi : IsUnit R)
    (hy : Y ∈ unitary (Op ι)) : IsUnit (transfer x w R + twice Y) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← norm_ne_zero_iff]
  apply right_ne_zero_of_mul
  apply left_ne_zero_of_mul
  rw [transfer_det hx hw hr hi hy]
  exact norm_ne_zero_iff.mpr (pen_pd (sq_pos_of_ne_zero hw) _).det_pos.ne'

theorem transfer_ld (hx : x ≠ 0) (hw : w ≠ 0) (hr : R.IsHermitian) (hi : IsUnit R)
    (hy : Y ∈ unitary (Op ι)) :
    ld (pen (w^2) (R+x • Y)) = ld (firstBlock R) + ld (transfer x w R + twice Y)
      + ld (secondBlock (ι := ι) x) := by
  have he := transfer_det hx hw hr hi hy
  have hn := he.trans_ne (norm_ne_zero_iff.mpr (pen_pd (sq_pos_of_ne_zero hw) _).det_pos.ne')
  have hn' := left_ne_zero_of_mul hn
  unfold ld
  rw [← he,log_mul hn' (right_ne_zero_of_mul hn),log_mul
    (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]


theorem transfer_off (hx : x ≠ 0) (hw : w ≠ 0) (hr : R.IsHermitian) (hi : IsUnit R)
    (hu : X ∈ unitary (Op ι)) (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnit (transfer x w R + z • twice X) := by
  rw [← twice_smul]
  exact transfer_unit hx hw hr hi (twist_polar_unit hz hu)

theorem transfer_average (hx : x ≠ 0) (hw : w ≠ 0) (hr : R.IsHermitian) (hi : IsUnit R)
    (hu : X ∈ unitary (Op ι)) :
    logP (w^2) x R X = ld (firstBlock R)
      + av (fun z : ℂ => ld (transfer x w R + z • twice X))
      + ld (secondBlock (ι := ι) x) := by
  have hc : Circ (fun z : ℂ => ld (transfer x w R + z • twice X)) := by
    have hd : Continuous (fun z : ℂ => (transfer x w R + z • twice X).det) :=
      Continuous.matrix_det (by fun_prop)
    intro z hz
    have hh := transfer_off hx hw hr hi hu z (by simpa [Metric.mem_sphere] using hz)
    exact (hd.norm.continuousAt.log
      (norm_ne_zero_iff.mpr (det_unit hh).ne_zero)).continuousWithinAt
  rw [← av_const (ld (firstBlock R)), ← av_const (ld (secondBlock (ι := ι) x)),
    ← av_add (circ_const _) hc,← av_add ((circ_const _).add hc) (circ_const _)]
  apply av_congr
  intro z hz
  rw [smul_comm z x,transfer_ld hx hw hr hi (twist_polar_unit hz hu),twice_smul]

theorem hermitian_diagonal_bound (hp : 0 < w) (hr : R.IsHermitian) (hi : IsUnit R)
    (hu : X ∈ unitary (Op ι)) (x : ℝ) : logP w x R X ≤ logP w x R 1 := by
  by_cases hx : x = 0
  · simp [logP,hx]
  have hw := (Real.sqrt_pos.mpr hp).ne'
  have ho : (1 : Op ι) ∈ unitary (Op ι) := (unitary _).one_mem
  have h : twice (1 : Op ι) = 1 := fromBlocks_one
  have he := transfer_off hx hw hr hi ho
  rw [h] at he
  rw [← Real.sq_sqrt hp.le,transfer_average hx hw hr hi hu,transfer_average hx hw hr hi ho,h]
  exact add_le_add_left (add_le_add_right
    (pencil_comparison (transfer_herm hr _ _) (twice_unit hu)
      (transfer_off hx hw hr hi hu) he) _) _

end FluxBound
end Kitaev
