module

public import Chiral.ChartTranspose
public import Chiral.FourierTrunc

/-!
# Operator norm lift of scalar approximants with no matrix-size penalty
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A : Op n}
variable {f : ℝ → ℝ} {m : ℕ} {ε : ℝ} {a : ℕ → ℂ}

def polyOp (a : ℕ → ℂ) (m : ℕ) (A : Op n) := ∑ j ∈ Finset.range m, a j • A^j

theorem Chart.poly_basis (c : Chart A) (a : ℕ → ℂ) (m : ℕ) :
    dress (star c.U) (polyOp a m A) = diagonal (fun i => polyAt a m (c.v i)) := by
  have he (j : ℕ) : dress (star c.U) (A^j) = rd (fun i => c.v i ^ j) := by
    rw [c.eval_pow,Chart.eval,dress_cancel' c.ok]
  have hs (f : ℕ → Op n) : dress (star c.U) (∑ j ∈ Finset.range m, f j) =
      ∑ j ∈ Finset.range m, dress (star c.U) (f j) := by
    simp only [dress,Finset.mul_sum,Finset.sum_mul]
  rw [polyOp,hs]
  simp only [dress_smul,he]
  ext i j
  by_cases hi : i=j <;> simp [hi,rd,polyAt,Matrix.sum_apply]

theorem Chart.poly_error (c : Chart A) (hb : ‖A‖ ≤ 10) (he : 0 ≤ ε)
    (h : ∀ x, |x| ≤ 10 → ‖(f x:ℂ)-polyAt a m x‖ ≤ ε) :
    ‖c.eval f - polyOp a m A‖ ≤ ε := by
  rw [← norm_dress (star_unit c.ok),dress_sub,Chart.eval,dress_cancel' c.ok,c.poly_basis,
    rd,diagonal_sub,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg he]
  intro i
  exact h _ ((c.eval_abs i).trans hb)

variable {L : ℕ} [NeZero L] {p : Cell L} {r s : ℕ} {B D : Op (Pin L)}

theorem poly_agree (h : Agree p r 2 B D) (a : ℕ → ℂ) (m : ℕ) :
    Agree p r (2*m) (polyOp a m B) (polyOp a m D) := by
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      Agree p r (2*m) (a j • B^j) (a j • D^j) :=
    ((h.pow j).smul (a j)).weaken (by rw [Finset.mem_range] at hj; omega)
  constructor
  · intro i k hik
    rw [polyOp,Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j hj => (he j hj).spread _ _ hik
  intro i k hik
  rw [polyOp,polyOp,Matrix.sum_apply,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j hj => (he j hj).rows _ _ hik

theorem pad_mul_entry (p : Cell L) (s : ℕ) (B : Op (Pin L)) (i j : Pin L) :
    (pad p s * B) i j = (near p (Patch.cell i) s:ℂ)*B i j := by rw [pad,rd,diagonal_mul]

theorem row_equal (h : Agree p r m B D) (hs : s+m ≤ r) : pad p s * B = pad p s * D := by
  ext i j
  rw [pad_mul_entry,pad_mul_entry,near]
  split
  next hi => rw [h.rows i j (by omega)]
  simp

theorem row_stop (h : Agree p r m B D) (hs : s+m ≤ r) : pad p s * B * (1-pad p r) = 0 := by
  rw [mul_sub,mul_one,sub_eq_zero]
  ext i j
  rw [pad_mul_entry,show pad p r = diagonal (fun i =>
    (near p (Patch.cell i) r : ℂ)) from rfl,mul_diagonal,pad_mul_entry,near,near]
  split
  next hi =>
    split
    · simp
    next hj =>
      have := rad_triangle p (Patch.cell i) (Patch.cell j)
      rw [h.spread i j (by omega),mul_zero,zero_mul]
  simp

end Shell
end Kitaev
