module

public import Chiral.EchoProcess

/-!
# Tracking the total coefficient norm and degree of a spin polynomial
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


inductive Tree : ℕ → ℝ → Family → Family → Prop
  | one : Tree 0 1 1 1
  | letter (i : Letter) : Tree 1 1 (word [i]) (mirror [i])
  | add {m : ℕ} {C D : ℝ} {A B X Y : Family} : Tree m C A B → Tree m D X Y → Tree m (C+D) (A+X) (B+Y)
  | mul {m n : ℕ} {C D : ℝ} {A B X Y : Family} : Tree m C A B → Tree n D X Y → Tree (m+n) (C*D) (A*X) (B*Y)
  | scale {m : ℕ} {C : ℝ} {A B : Family} (z : ℂ) : Tree m C A B → Tree m (‖z‖*C) (z • A) (star z • B)
  | weaken {m n : ℕ} {C D : ℝ} {A B : Family} : Tree m C A B → m ≤ n → C ≤ D → Tree n D A B

namespace Tree

theorem word_of (l : List Letter) : Tree l.length 1 (word l) (mirror l) := by
  induction l with
  | nil =>
    simpa only [mirror,List.length_nil,pow_zero,one_smul,show word [] = 1 from rfl] using one
  | cons i l ih =>
    have h := (letter i).mul ih
    rw [← word_append,← mirror_append,one_mul,add_comm] at h
    exact h

theorem nn (h : Tree m C A B) : 0 ≤ C := by
  induction h with
  | weaken _ _ hl ih => exact ih.trans hl
  | _ => positivity

theorem bound (h : Tree m C A B) (t : View) : ‖A t‖ ≤ C ∧ ‖B t‖ ≤ C := by
  induction h with
  | one => simp
  | letter i => simp [mirror,word,View.op,View.atom]
  | add _ _ ih ik =>
    exact ⟨(norm_add_le _ _).trans (add_le_add ih.1 ik.1),
      (norm_add_le _ _).trans (add_le_add ih.2 ik.2)⟩
  | mul h _ ih ik =>
    exact ⟨(norm_mul_le _ _).trans (mul_le_mul ih.1 ik.1 (norm_nonneg _) h.nn),
      (norm_mul_le _ _).trans (mul_le_mul ih.2 ik.2 (norm_nonneg _) h.nn)⟩
  | scale z _ ih =>
    simp only [Pi.smul_apply,norm_smul,norm_star]
    exact ⟨mul_le_mul_of_nonneg_left ih.1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)⟩
  | weaken _ _ hl ih => exact ⟨ih.1.trans hl,ih.2.trans hl⟩

theorem echo (h : Tree m C A B) : Echo A B := by
  induction h with
  | one =>
    simpa only [mirror,List.length_nil,pow_zero,one_smul,show word [] = 1 from rfl] using echo_word []
  | letter i => exact echo_word [i]
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | scale z _ ih => exact ih.smul z
  | weaken _ _ _ ih => exact ih

theorem zero (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : Tree n c 0 0 := by
  simpa only [star_zero,zero_smul] using (one.scale 0).weaken (Nat.zero_le n)
    (show ‖(0:ℂ)‖*1 ≤ c by simpa)

theorem sum_three {A B : Axis → Family} (h : ∀ i, Tree n C (A i) (B i)) :
    Tree n (3*C) (∑ i, A i) (∑ i, B i) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three,show 3*C = C+C+C by ring]
  exact ((h 0).add (h 1)).add (h 2)

end Tree

end PlaneSpin
end Kitaev
