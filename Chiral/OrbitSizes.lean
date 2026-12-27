module

public import Chiral.OrbitBudget

/-!
# Simultaneous choice of spatial and spectral truncations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

structure Sizes (s r m w n l : ℕ) : Prop where
  power : 2*l+6 ≤ n
  loops : 60 ≤ m
  high : n ≤ m
  width : m ≤ w
  stage : s + m*(4*(2*w)) ≤ r
  edge : 2*w+1 ≤ r

theorem Sizes.inner (h : Sizes s r m w n l) : s ≤ r := by have := h.stage; omega
theorem Sizes.room (h : Sizes s r m w n l) : r+2*w+1 ≤ 2*r := by have := h.edge; omega

theorem Sizes.spread (h : Sizes s r m w n l) (j : ℕ) :
    Sizes s (reach r j) (grow m j) (grow w j) n l := by
  have hv : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have hv' : 1 ≤ 4^j := Nat.one_le_pow _ _ (by decide)
  have he : (2:ℕ)^j*2^j = 4^j := by rw [← mul_pow]; norm_num
  have ht : 2^j ≤ 4^j := by gcongr; norm_num
  refine ⟨h.power,h.loops.trans (Nat.le_mul_of_pos_right _ hv),
    h.high.trans (Nat.le_mul_of_pos_right _ hv),Nat.mul_le_mul_right _ h.width,?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right (4^j) h.stage)
    rw [add_mul,grow,grow,show m*2^j*(4*(2*(w*2^j))) = m*(4*(2*w))*(4^j) by
      rw [← he]; ring]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hv') _
  apply le_trans _ (Nat.mul_le_mul_right (4^j) h.edge)
  rw [add_mul,grow,← mul_assoc,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) hv'

theorem Sizes.path (h : Sizes s r m w n l) (hnc : MaskCost n c)
    (hL : 2 ≤ L) (hx : Near x) (hy : Near y) (hκ : |κ| ≤ Patch.maxMass 80)
    (ht : 0 < t) (p : Cell L) (k : Gauge L) :
    PolarTravel p r (2*w) (spent c t n w) (Shell.high k x y κ t) :=
  hnc.mask_travel hL hx hy (hκ.trans (Patch.maxMass_le _))
    (lt_of_lt_of_le (by decide : 0 < 60) (h.loops.trans h.width))
    (h.high.trans h.width) ht (by linarith : t ≤ 2*t) p r k

end Soft
end Kitaev
