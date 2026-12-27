module

public import Chiral.PeriodicOrders

/-!
# Two graded Clifford derivatives on even observables
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Frequency
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B C X Y V W Z P : Op d}

def evenD (X A : Op d) := (2:ℂ)⁻¹ • (X*A-A*X)
def oddD (X A : Op d) := (2:ℂ)⁻¹ • (X*A+A*X)
def pairD (X Y A : Op d) := oddD Y (evenD X A)

omit [DecidableEq d] in
theorem even_zero (h : Commute X A) : evenD X A = 0 := by
  rw [evenD,h.eq,sub_self,smul_zero]

omit [DecidableEq d] in
theorem even_mul (X A B : Op d) :
    evenD X (A*B) = evenD X A * B + A * evenD X B := by
  simp only [evenD,Matrix.mul_smul,Matrix.smul_mul,sub_mul,mul_sub,mul_assoc,smul_sub]
  abel

omit [DecidableEq d] in
theorem even_sub (X A B : Op d) :
    evenD X (A-B) = evenD X A - evenD X B := by
  simp only [evenD,sub_mul,mul_sub,smul_sub]; abel

omit [DecidableEq d] in
theorem even_add (X A B : Op d) :
    evenD X (A+B) = evenD X A + evenD X B := by
  simp only [evenD,add_mul,mul_add,smul_sub,smul_add]; abel

omit [DecidableEq d] in
theorem even_scale (X A : Op d) (z : ℂ) :
    evenD X (z • A) = z • evenD X A := by
  rw [evenD,evenD,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_comm]

omit [DecidableEq d] in
theorem even_star (hx : star X = X) (A : Op d) : evenD X (star A) = -star (evenD X A) := by
  rw [evenD,evenD,star_smul,star_inv₀,star_ofNat,star_sub,star_mul,star_mul,hx,
    ← smul_neg,neg_sub]

theorem even_one (X : Op d) : evenD X 1 = 0 := even_zero (Commute.one_right _)

omit [DecidableEq d] in
theorem pair_scale (X Y A : Op d) (z : ℂ) : pairD X Y (z • A) = z • pairD X Y A := by
  rw [pairD,pairD,even_scale,oddD,oddD,Matrix.smul_mul,Matrix.mul_smul,← smul_add,smul_comm]

omit [DecidableEq d] in
theorem pair_add (X Y A B : Op d) : pairD X Y (A+B) = pairD X Y A + pairD X Y B := by
  simp only [pairD,even_add,oddD,add_mul,mul_add,smul_add]
  abel

omit [DecidableEq d] in
theorem pair_mul (X Y A B : Op d) : pairD X Y (A*B) =
    pairD X Y A * B + A * pairD X Y B - evenD X A * evenD Y B + evenD Y A * evenD X B := by
  rw [pairD,pairD,pairD,even_mul]
  simp only [oddD,evenD,Matrix.mul_smul,Matrix.smul_mul,add_mul,mul_add,sub_mul,mul_sub,
    smul_sub,smul_add,mul_assoc]
  abel

omit [DecidableEq d] in
theorem pair_vanish (hx : Commute X A) (Y : Op d) : pairD X Y A = 0 := by
  rw [pairD,even_zero hx,oddD,zero_mul,mul_zero,add_zero,smul_zero]

omit [DecidableEq d] in
theorem pair_swap (hc : Commute (X*Y+Y*X) A) : pairD X Y A = -pairD Y X A := by
  have h := congrArg ((2:ℂ)⁻¹ • ·) (even_zero hc)
  simp only [pairD,oddD,evenD,Matrix.mul_smul,Matrix.smul_mul,add_mul,mul_add,sub_mul,mul_sub,
    smul_sub,smul_add,mul_assoc,smul_zero] at *
  rw [← add_eq_zero_iff_eq_neg]
  apply Eq.trans _ h
  abel

omit [DecidableEq d] in
theorem pair_repeat (hc : Commute (Y*Y) A) : pairD Y Y A = 0 := by
  have h := congrArg ((2:ℂ)⁻¹ • ·) (even_zero hc)
  simp only [pairD,oddD,evenD,Matrix.mul_smul,Matrix.smul_mul,sub_mul,mul_sub,
    smul_sub,smul_add,mul_assoc,smul_zero] at *
  apply Eq.trans _ h
  abel

omit [DecidableEq d] in
theorem pair_sandwich (hx : Commute X P) (hy : Commute Y P) (A : Op d) :
    pairD X Y (P*A*P) = P * pairD X Y A * P := by
  simp only [pair_mul,pair_vanish hx,even_zero hx,even_zero hy,zero_mul,mul_zero,
    sub_zero,add_zero,zero_add]

end Wick
end Kitaev
