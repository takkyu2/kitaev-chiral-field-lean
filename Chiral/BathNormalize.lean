module

public import Chiral.BathProjection

/-!
# Error of one step of Gram–Schmidt for the cyclic measure
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

variable {s : Profile} {n : ℕ} {p q : Family} {x y : ℝ → ℝ}

theorem projection_bound (hp : Almost L s (n+1) p) (hq : Ortho L s n q) (hc : close L s n p q) :
    2 * size L s (proj L s n (p n) q) + ε ≤ radius n := by
  apply le_trans _ (radius_sum n)
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left ((size_sum L s n _).trans ?_) (by norm_num)
  apply Finset.sum_le_sum
  intro j hj
  have hj := Finset.mem_range.mp hj
  have hpn : size L s (p n) ≤ 11 / 10 := by
    have h := (abs_le.mp (hp.size_diff (Nat.lt_succ_self n))).2
    norm_num [ε] at h
    linarith
  have hm := hp n (Nat.lt_succ_self _) j (by omega)
  rw [ite_eq_right (show n ≠ j by omega),sub_zero] at hm
  have hcs := (prod_cs L s (p n) (q j - p j)).trans (mul_le_mul hpn (hc j hj)
    (size_nn _ _ _) (by norm_num))
  rw [prod_sub'] at hcs
  rw [size_scale,hq.size_eq hj,mul_one]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hm).1,(abs_le.mp hm).2,
    (abs_le.mp hcs).1,(abs_le.mp hcs).2]

theorem normalize (x : ℝ → ℝ) (h : 0 < size L s x) :
    let y := (size L s x)⁻¹ • x
    integrate L s y y = 1 ∧ size L s (y - x) = |size L s x - 1| := by
  dsimp only
  constructor
  · rw [prod_scale,prod_scale',← size_sq]
    field_simp
  rw [show (size L s x)⁻¹ • x - x = ((size L s x)⁻¹ - 1) • x by rw [sub_smul,one_smul],
    size_scale,show |(size L s x)⁻¹ - 1| * size L s x = |((size L s x)⁻¹ - 1) * size L s x|
      by rw [abs_mul,abs_of_pos h],sub_mul,inv_mul_cancel₀ h.ne',one_mul,
    abs_sub_comm]

theorem next_vector (hn : n < 15) (hp : Almost L s (n+1) p) (hq : Ortho L s n q)
    (hc : close L s n p q) :
    ∃ y, integrate L s y y = 1 ∧ (∀ i < n, integrate L s y (q i) = 0) ∧
      size L s (y - p n) ≤ radius n := by
  let r := proj L s n (p n) q
  let x := p n - r
  have hb : 2 * size L s r + ε ≤ radius n := projection_bound hp hq hc
  have he : size L s (x - p n) = size L s r := by
    rw [show x - p n = -r by unfold x; abel,size_neg]
  have hs := abs_le.mp (hp.size_diff (Nat.lt_succ_self n))
  have hh := size_lip L s x (p n)
  rw [he] at hh
  have hx : 0 < size L s x := by
    linarith [(abs_le.mp hh).1,size_nn L s r,rad_hi hn]
  obtain ⟨hy,hd⟩ := normalize x hx
  refine ⟨_,hy,?_,?_⟩
  · intro i hi
    rw [prod_scale,residual_perp _ hq hi,mul_zero]
  have ht := size_add L s ((size L s x)⁻¹ • x - x) (x - p n)
  rw [sub_add_sub_cancel,hd,he] at ht
  refine ht.trans ?_
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

end Bath

end Defect
end Kitaev
