module

public import Chiral.Probe

/-!
# The part of a local commutator seen by an overlapping ball
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {ι : Type}

theorem project_bracket (T : List (Index (Site L))) (h : ∀ i ∈ T, Commute Y (gen i))
    (X : Obs L) : project T (bracket X Y) = bracket (project T X) Y := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    have hi := h i List.mem_cons_self
    have he := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    change average i (project T (bracket X Y)) = bracket (average i (project T X)) Y
    rw [he,average,average,bracket,bracket,Pauli.swap,Pauli.swap,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,
      add_mul,mul_add,mul_sub,sub_mul]
    rw [← mul_assoc (gen i) (project T X) Y,mul_assoc _ Y (gen i),hi.eq,
      ← mul_assoc,← mul_assoc (gen i) Y,hi.symm.eq]
    congr 1
    noncomm_ring

def visible (p : Cell L) (B : ℕ) (Y X : Obs L) :=
  probe p B (bracket X Y) - bracket (probe p B X) Y

theorem visible_zero (hl : Local (q,false) s Y) (hd : s+B < rad q p) (X : Obs L) :
    visible p B Y X = 0 := by
  have he : eraseBall p B (bracket X Y) = bracket (eraseBall p B X) Y :=
    project_bracket _ (probe_outside hl hd) _
  rw [visible,probe_eq,probe_eq,he,bracket,bracket,bracket,sub_mul,mul_sub]
  abel

theorem visible_sum (p : Cell L) (B : ℕ) (Y : ι → Obs L) (X : Obs L) (T : Finset ι) :
    visible p B (∑ j ∈ T, Y j) X = ∑ j ∈ T, visible p B (Y j) X := by
  simp only [visible,bracket,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,map_sum]

theorem visible_cost (p : Cell L) (B : ℕ) (Y X : Obs L) :
    ‖visible p B Y X‖ ≤ 2*‖bracket Y X‖+2*‖Y‖*‖probe p B X‖ := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [show bracket X Y = - bracket Y X by rw [bracket,bracket,neg_sub],map_neg,norm_neg]
    exact probe_norm _ _ _
  exact (bracket_le _ _).trans_eq (by ring)

end Scale
end Kitaev
