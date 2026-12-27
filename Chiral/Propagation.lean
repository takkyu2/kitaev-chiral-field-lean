module

public import Chiral.Outside
public import Chiral.SignMatrix

/-!
# Finite propagation of the sign polynomial from rows alone
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open SignApprox
open Patch (cell)

variable {L : ℕ} [NeZero L] {p : Cell L} {R m n : ℕ} {A B C D : Op (Pin L)}

/-- Radius of propagation of the first matrix, with equality of both rows
whenever this radius fits inside the comparison ball. -/
structure Agree (p : Cell L) (R n : ℕ) (A B : Op (Pin L)) : Prop where
  spread : ∀ i j, n < rad (cell i) (cell j) → A i j = 0
  rows : ∀ i j, rad p (cell i) + n ≤ R → A i j = B i j

omit [NeZero L] in
theorem Agree.weaken (h : Agree p R n A B) (hm : n ≤ m) : Agree p R m A B :=
  ⟨fun i j hij => h.spread i j (by omega),fun i j hij => h.rows i j (by omega)⟩

omit [NeZero L] in
theorem Agree.add (h : Agree p R n A B) (k : Agree p R n C D) :
    Agree p R n (A+C) (B+D) where
  spread i j hij := by rw [Matrix.add_apply,h.spread i j hij,k.spread i j hij,zero_add]
  rows i j hij := by rw [Matrix.add_apply,Matrix.add_apply,h.rows i j hij,k.rows i j hij]

omit [NeZero L] in
theorem Agree.sub (h : Agree p R n A B) (k : Agree p R n C D) :
    Agree p R n (A-C) (B-D) where
  spread i j hij := by rw [Matrix.sub_apply,h.spread i j hij,k.spread i j hij,sub_zero]
  rows i j hij := by rw [Matrix.sub_apply,Matrix.sub_apply,h.rows i j hij,k.rows i j hij]

omit [NeZero L] in
theorem Agree.smul {F : Type} [SMulZeroClass F ℂ] (h : Agree p R n A B) (c : F) :
    Agree p R n (c • A) (c • B) where
  spread i j hij := by rw [Matrix.smul_apply,h.spread i j hij,smul_zero]
  rows i j hij := by rw [Matrix.smul_apply,Matrix.smul_apply,h.rows i j hij]

omit [NeZero L] in
theorem Agree.one : Agree p R n 1 1 where
  spread i j hij := by
    rw [Matrix.one_apply_ne]
    rintro rfl
    simp at hij
  rows _ _ _ := rfl

theorem Agree.mul (h : Agree p R n A B) (k : Agree p R m C D) :
    Agree p R (n+m) (A*C) (B*D) where
  spread i j hij := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : n < rad (cell i) (cell t)
    · rw [h.spread i t ht,zero_mul]
    have hh := rad_triangle (cell i) (cell t) (cell j)
    rw [k.spread t j (by omega),mul_zero]
  rows i j hij := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [← h.rows i t (by omega)]
    by_cases ht : n < rad (cell i) (cell t)
    · rw [h.spread i t ht,zero_mul,zero_mul]
    have hh := rad_triangle p (cell i) (cell t)
    rw [k.rows t j (by omega)]

theorem Agree.pow (h : Agree p R n A B) (j : ℕ) :
    Agree p R (j*n) (A^j) (B^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ j ih => rw [pow_succ,pow_succ,Nat.succ_mul]; exact ih.mul h

theorem Agree.poly (h : Agree p R 2 A B) (j : ℕ) :
    Agree p R (j*4+2) (SignApprox.trunc A j) (SignApprox.trunc B j) := by
  have hs : Agree p R 2 (scaled A) (scaled B) := h.smul _
  have ht : Agree p R 4 (SignApprox.step A) (SignApprox.step B) := Agree.one.sub (hs.mul hs)
  induction j with
  | zero => exact hs
  | succ j ih =>
    rw [SignApprox.trunc,SignApprox.trunc]
    exact (ih.weaken (by omega)).add (((ht.pow _).mul hs).smul _)

theorem Agree.approx (h : Agree p R 2 A B) (j : ℕ) :
    Agree p R (j*4+2) (SignApprox.approx A j) (SignApprox.approx B j) :=
  (Agree.one.add (h.poly j)).smul _

theorem Agree.entries (h : Agree p R 2 A B) {ε : ℝ}
    (ha : ‖Majorana.occupation A - SignApprox.approx A n‖ ≤ ε / 2)
    (hb : ‖Majorana.occupation B - SignApprox.approx B n‖ ≤ ε / 2)
    (i j : Pin L) (hi : rad p (cell i) + (n*4+2) ≤ R) :
    ‖Majorana.occupation A i j - Majorana.occupation B i j‖ ≤ ε := by
  have hh := (entry_le _ i j).trans ha
  have ht := (entry_le _ i j).trans hb
  rw [Matrix.sub_apply] at hh ht
  rw [← (h.approx n).rows i j hi,norm_sub_rev] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh ht).trans (by linarith))

end Paths
end Kitaev
