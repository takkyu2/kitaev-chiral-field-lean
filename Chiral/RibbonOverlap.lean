module

public import Chiral.RibbonFusion

/-!
# Exact overlap of the joint eigenbases on the crossing strips
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder


/-- Joint eigenbasis. Columns are in the order 1, σ, ψ. -/
def joint (a : Bool) : M3 :=
  let q : ℂ := root/2
  if a then !![q,0,q; q,0,-q; 0,1,0] else !![q,0,q; 0,1,0; q,0,-q]

def signs : M3 := !![1,0,0; 0,-1,0; 0,0,1]
def values : M3 := !![root,0,0; 0,0,0; 0,0,-root]

def overlaps : M3 := !![(1:ℂ)/2,root/2,1/2; root/2,0,-(root/2); 1/2,-(root/2),1/2]

theorem joint_unit (a : Bool) : joint a ∈ unitary M3 := by
  constructor <;> cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [joint,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [map_ofNat]

theorem diagonal_psi (a : Bool) : psi a * joint a = joint a * signs := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [joint,psi,signs,Matrix.mul_apply,Fin.sum_univ_succ]

theorem diagonal_sigma (a : Bool) : sigma a * joint a = joint a * values := by
  rw [sigma,Matrix.smul_mul]
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [exchangePair,joint,values,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring

theorem change_basis (a : Bool) : star (joint a) * joint (!a) = overlaps := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [joint,overlaps,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [map_ofNat]

end Ribbon
end Kitaev
