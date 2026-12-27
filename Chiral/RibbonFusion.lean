module

public import Chiral.RibbonLogical

/-!
# Ising fusion relations and a nonzero anticommuting pair
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder


def psi (a : Bool) : M3 :=
  if a then !![1,0,0; 0,1,0; 0,0,-1] else !![1,0,0; 0,-1,0; 0,0,1]

def exchangePair (a : Bool) : M3 :=
  if a then !![0,1,0; 1,0,0; 0,0,0] else !![0,0,1; 0,0,0; 1,0,0]

def root : ℂ := (Real.sqrt 2 : ℂ)
def sigma (a : Bool) : M3 := root • exchangePair a

@[simp] theorem root_squared : root^2 = 2 := by
  rw [root,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

@[simp] theorem root_mul : root*root = 2 := by rw [← sq,root_squared]
@[simp] theorem root_star : star root = root := by simp [root]
@[simp] theorem root_conj : conj root = root := by simp [root]
theorem root_ne : root ≠ 0 := by unfold root; positivity
theorem root_norm : ‖root‖ = Real.sqrt 2 := by simp [root]

theorem psi_star (a : Bool) : star (psi a) = psi a := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [psi]

theorem exchange_star (a : Bool) : star (exchangePair a) = exchangePair a := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [exchangePair]

theorem sigma_star (a : Bool) : star (sigma a) = sigma a := by
  rw [sigma,star_smul,root_star,exchange_star]

theorem psi_square (a : Bool) : psi a * psi a = 1 := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [psi,Matrix.mul_apply,Fin.sum_univ_succ]

theorem psi_sigma (a : Bool) : psi a * sigma a = sigma a := by
  rw [sigma,Matrix.mul_smul]
  congr 1
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [psi,exchangePair,Matrix.mul_apply,Fin.sum_univ_succ]

theorem sigma_psi (a : Bool) : sigma a * psi a = sigma a := by
  simpa only [star_mul,sigma_star,psi_star] using congrArg star (psi_sigma a)

theorem sigma_square (a : Bool) : sigma a * sigma a = 1 + psi a := by
  rw [sigma,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_mul,two_smul]
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [psi,exchangePair]

theorem cross_neg (a : Bool) : psi a * sigma (!a) = -(sigma (!a) * psi a) := by
  rw [sigma,Matrix.smul_mul,Matrix.mul_smul,← smul_neg]
  congr 1
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [psi,exchangePair,Matrix.mul_apply,Fin.sum_univ_succ]

theorem cross_ne (a : Bool) : psi a * sigma (!a) ≠ 0 := by
  intro h
  have he := congrArg (fun M => M 0 (partner (!a))) h
  cases a <;> simp [psi,sigma,exchangePair,partner,Matrix.mul_apply,Fin.sum_univ_succ,root_ne] at he

end Ribbon
end Kitaev
