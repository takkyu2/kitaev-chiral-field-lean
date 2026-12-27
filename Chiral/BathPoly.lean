module

public import Chiral.BathMoment

/-!
# Integer evaluation of polynomial Gram matrices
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

open Coeff

def weight₁ : Vector → ℤ
  | [] => 0
  | a :: p => |a| + weight₁ p

theorem ev_bound {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (p : Vector) :
    |ev x p| ≤ (weight₁ p:ℝ) := by
  induction p with
  | nil => simp [ev,weight₁]
  | cons a p ih =>
    rw [ev,weight₁,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans ih

def weighted (L : ℕ) [NeZero L] (s : Profile) (j : ℕ) (p : Vector) : ℝ :=
  meanCell fun k : Cell L => energyFrac k ^ j * ev (energyFrac k) p * weightAt s k

def dotTab (s : Profile) (j : ℕ) : Vector → ℤ
  | [] => 0
  | a :: p => a * sample s j + dotTab s (j+1) p

theorem on_cons (L : ℕ) [NeZero L] (s : Profile) (j : ℕ) (a : ℤ) (p : Vector) :
    weighted L s j (a :: p) = (a:ℝ) * mu L s j + weighted L s (j+1) p := by
  rw [weighted,mu,weighted,← mean_scale,← Defect.mean_add]
  apply congrArg meanCell
  funext k
  rw [ev,pow_succ]
  ring

theorem eval_error (hL : 10^430 ≤ L) (s : Profile) (j : ℕ) (p : Vector)
    (hl : j + p.length ≤ 122) :
    |2 * (Scan.unit:ℝ) * weighted L s j p - (dotTab s j p:ℝ)| ≤ 9 * (weight₁ p:ℝ) := by
  induction p generalizing j with
  | nil => simp [weighted,ev,dotTab,weight₁,mean_const]
  | cons a p ih =>
    rw [List.length_cons] at hl
    have hx := sample_error hL s (j := j) (by omega)
    have hh := ih (j+1) (by omega)
    rw [on_cons,dotTab,weight₁,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_abs]
    set d := (Scan.unit:ℝ)
    rw [show 2*d*((a:ℝ)*mu L s j+weighted L s (j+1) p) -
          (a * (sample s j:ℝ) + (dotTab s (j+1) p:ℝ)) =
        (a:ℝ)*(2*d*mu L s j - (sample s j:ℝ)) +
        (2*d*weighted L s (j+1) p - (dotTab s (j+1) p:ℝ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,mul_add,mul_comm (9:ℝ) |(a:ℝ)|]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hh

def base : ℤ := 10^32

def scalar (a : ℤ) : ℝ := (a:ℝ) / base

def row (p : Vector) (x : ℝ) := ev x p / (base:ℝ)

def pair (s : Profile) (p q : Vector) (k : ℤ) : Bool :=
  let v := times p q
  decide (v.length ≤ 122 ∧
    |dotTab s 0 v - k * 2 * Scan.unit * base^2| + 9 * weight₁ v ≤ 2 * 10^88)

def ε : ℝ := 1 / 10^20

theorem product_eq (L : ℕ) [NeZero L] (s : Profile) (p q : Vector) :
    (base:ℝ)^2 * integrate L s (row p) (row q) = weighted L s 0 (times p q) := by
  rw [integrate,← mean_scale,weighted]
  apply congrArg meanCell
  funext k
  rw [row,row,ev_times,pow_zero,one_mul]
  have hb : (base:ℝ) ≠ 0 := by norm_num [base]
  field_simp

theorem pair_bound (hL : 10^430 ≤ L) {s : Profile} {p q : Vector} {k : ℤ}
    (h : pair s p q k = true) : |integrate L s (row p) (row q) - (k:ℝ)| ≤ ε := by
  simp only [pair,decide_eq_true_eq] at h
  have hx := eval_error hL s 0 (times p q) (by simpa using h.1)
  have he : |(dotTab s 0 (times p q):ℝ) - (k:ℝ) * 2 * (Scan.unit:ℝ) * (base:ℝ)^2| +
            9 * (weight₁ (times p q):ℝ) ≤ 2 * 10^88 := by exact_mod_cast h.2
  rw [← product_eq] at hx
  norm_num only [Scan.unit,base,Int.cast_pow,Int.cast_ofNat,ε] at hx he ⊢
  rw [abs_le] at hx ⊢
  have hh := abs_le.mp (le_sub_iff_add_le.mpr he)
  constructor <;> linarith

end Bath

end Defect
end Kitaev
