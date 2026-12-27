module

public import Chiral.MainStatement

/-!
# Permuting the three bond directions on the original periodic lattice
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AxisChange
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {L : ℕ}
/-- B is shifted relative to A to allow the within-cell bond to move. -/
def linear (π : Equiv.Perm Axis) (p : Cell L) : Cell L :=
  p.1 • (offset L (π 0) - offset L (π 2)) +
  p.2 • (offset L (π 1) - offset L (π 2))

theorem linear_add (π : Equiv.Perm Axis) (p q : Cell L) :
    linear π (p + q) = linear π p + linear π q := by
  simp only [linear,Prod.fst_add,Prod.snd_add,add_smul]
  abel

theorem linear_sub (π : Equiv.Perm Axis) (p q : Cell L) :
    linear π (p - q) = linear π p - linear π q := by
  simp only [linear,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel

theorem linear_smul (π : Equiv.Perm Axis) (u : ZMod L) (p : Cell L) :
    linear π (u • p) = u • linear π p := by
  simp only [linear,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,smul_add]

theorem linear_offset (π : Equiv.Perm Axis) (i : Axis) :
    linear π (offset L i) = offset L (π i) - offset L (π 2) := by
  fin_cases i <;> simp [linear,offset]

theorem linear_left (π : Equiv.Perm Axis) (p : Cell L) :
    linear π.symm (linear π p) = p := by
  have he (i : Axis) : linear π.symm (offset L (π i) - offset L (π 2)) = offset L i := by
    rw [linear_sub,linear_offset,linear_offset,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rw [sub_sub_sub_cancel_right,show offset L 2 = 0 by simp [offset],sub_zero]
  conv_lhs => arg 2; unfold linear
  rw [linear_add,linear_smul,linear_smul,he,he]
  ext <;> simp [offset]

def cells (π : Equiv.Perm Axis) : Equiv.Perm (Cell L) where
  toFun := linear π
  invFun := linear π.symm
  left_inv := linear_left π
  right_inv := linear_left π.symm

def sites (π : Equiv.Perm Axis) : Equiv.Perm (Site L) where
  toFun i := (linear π i.1 + if i.2 then offset L (π 2) else 0, i.2)
  invFun j := (linear π.symm j.1 + if j.2 then offset L (π.symm 2) else 0, j.2)
  left_inv := by
    rintro ⟨p,b⟩
    cases b <;> simp [linear_add,linear_left,linear_offset,show offset L 2 = 0 by simp [offset]]
  right_inv := by
    rintro ⟨p,b⟩
    have he : linear π (linear π.symm p) = p := linear_left π.symm p
    cases b <;> simp [linear_add,he,linear_offset,
      show offset L 2 = 0 by simp [offset]]

theorem sites_nbr (π : Equiv.Perm Axis) (i : Site L) (a : Axis) :
    sites π (nbr i a) = nbr (sites π i) (π a) := by
  obtain ⟨p,b⟩ := i
  cases b <;> simp [sites,nbr,linear_add,linear_sub,linear_offset] <;> abel

end AxisChange
end Kitaev
