module

public import Chiral.Green
public import Chiral.EdgeUpdate

/-!
# Schur block inverse and its four entries needed by the rank-two formula
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid FluxBound
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]

def kernel (x : ℝ) (T R : Op d) :=
  fromBlocks (x • R) (-(T*R)) (star (T*R)) R

theorem inv_block {x : ℝ} {T R : Op d} (ht : T*star T = star T*T)
    (hr : star R = R) (hc : Commute R (star T)) (hi : pen x T * R = 1) :
    block x T * kernel x T R = 1 := by
  rw [pen,add_mul,Matrix.smul_mul,one_mul,mul_assoc] at hi
  have hj : x • R + T * (star T * R) = 1 := by
    rw [← mul_assoc,ht,mul_assoc,hi]
  rw [block,kernel,fromBlocks_multiply,star_mul,hr,hc.eq]
  rw [add_comm] at hi
  simp [hi,hj,fromBlocks_one]

theorem inv_hop {x : ℝ} (hx : 0 < x) :
    block x (hop L) * kernel x (hop L) (green L x) = 1 := by
  apply inv_block (hop_normal L) (green_star L x) _ (green_inverse L hx)
  show green L x * star (hop L) = star (hop L) * green L x
  simp only [green,hop,fft_star,fft_mul]
  congr 1
  funext k
  exact mul_comm _ _

theorem det_ratio {T R : Op d} (i j : d) {x u m v : ℝ}
    (hi : block x T * kernel x T R = 1)
    (ha : R i i = (v:ℂ)) (hb : R j j = (v:ℂ)) (hc : (T*R) i j = (m:ℂ))
    (hv : x*v = u) (hm : 3*m = 1-u) (_hx : 0 < x) :
    (pen x (reflectAt T i j)).det = (pen x T).det * (pencilRatio x u : ℂ) := by
  have he : (1-2*m)^2 + 4*(x*v)*v = pencilRatio x u := by
    rw [pencilRatio,← hv]
    have hd : m = (1-x*v)/3 := by linarith
    rw [hd]; field_simp; ring
  rw [← block_det,← block_det,block_update,update hi]
  congr 1
  rw [← he]
  simp only [kernel,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.star_apply,Matrix.neg_apply,Matrix.smul_apply,hc,ha,hb]
  simp [Complex.real_smul]
  ring

end Defect
end Kitaev
