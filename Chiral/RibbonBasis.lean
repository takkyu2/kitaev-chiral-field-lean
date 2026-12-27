module

public import Chiral.RibbonReverse

/-!
# Common phases of an ordered vacuum triple
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}
variable {u t : Ket d} {z : ℂ}

abbrev Triad (d : Type) := Fin 3 → Ket d

/-- Physical vacua in order (--),(-+),(+-). The index matches the transverse coordinate. -/
def partner (a : Bool) : Fin 3 := if a then 1 else 2

def hol (i : Fin 3) (a : Bool) := if i = partner a then (1:ℂ) else -1

@[simp] theorem partner_ne (a : Bool) : partner a ≠ 0 := by cases a <;> decide
@[simp] theorem opposite_ne (a : Bool) : partner a ≠ partner (!a) := by cases a <;> decide

theorem sum_reorder {E : Type} [AddCommMonoid E] (f : Fin 3 → E) (a : Bool) :
    ∑ i, f i = f 0 + f (partner a) + f (partner (!a)) := by
  cases a <;> simp [Fin.sum_univ_succ,partner] <;> abel

structure Basis3 (P : Op d) (c : Triad d) : Prop where
  normal : ∀ i, ‖c i‖ = 1
  orth : ∀ i j, i ≠ j → inner ℂ (c i) (c j) = 0
  total : ∑ i, pure (c i) = P

variable {c : Triad d} {i j : Fin 3}

theorem Basis3.on_ray (h : Basis3 P c) (i j : Fin 3) :
    act (pure (c i)) (c j) = if i = j then c i else 0 := by
  split
  next e => subst j; exact self_pure (h.normal _)
  next e => rw [act_pure,h.orth _ _ e,zero_smul]

theorem Basis3.fixes_ray (h : Basis3 P c) (i : Fin 3) : act P (c i) = c i := by
  rw [← h.total,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,act_add,act_add]
  fin_cases i <;> simp [h.on_ray]

omit [DecidableEq d] in
theorem Basis3.sum_pair (h : Basis3 P c) (a : Bool) :
    P = pure (c 0) + pure (c (partner a)) + pure (c (partner (!a))) :=
  h.total.symm.trans (sum_reorder _ a)

omit [Fintype d] [DecidableEq d] in
theorem pure_phase (hz : ‖z‖ = 1) (v : Ket d) : pure (z • v) = pure v := by
  ext i j
  simp [pure,vecMulVec]
  rw [mul_mul_mul_comm z,Complex.mul_conj',hz]
  simp

omit [DecidableEq d] in
theorem Basis3.rephase (h : Basis3 P c) {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    Basis3 P (fun i => z i • c i) where
  normal i := by rw [norm_smul,hz,h.normal,one_mul]
  orth i j e := by rw [inner_smul_left,inner_smul_right,h.orth i j e,mul_zero,mul_zero]
  total := by simpa only [pure_phase (hz _)] using h.total

end Ribbon
end Kitaev
