module

public import Chiral.PlaneEnergy

/-!
# Only finitely many cells contribute to each nested commutator
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace GNS
open Filter Frequency Paths Propagation Pauli WeakSpin SpinLimit
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {Q : Input} {L : ℕ} [NeZero L] {p q : Cell L} {m n k r : ℕ}
variable {S : Finset (Cell L)} {X Y H : Obs L} {u a b : ℝ}

def OnCells (S : Finset (Cell L)) (X : Obs L) :=
  ∀ j : Site L, j.1 ∉ S → ∀ a, Commute X (σ j a)

theorem on_ball (h : Local (p,false) r X) : OnCells (Propagation.cells p r) X :=
  fun j hj => h j (lt_of_not_ge (mt cells_mem.mpr hj))

theorem OnCells.more (h : OnCells S X) (hy : Local (p,false) 1 Y) :
    OnCells (S ∪ Propagation.cells p 1) (bracket Y X) := by
  intro j hj a
  have hx := h j (fun hh => hj (Finset.mem_union_left _ hh)) a
  have hu := on_ball hy j (fun hh => hj (Finset.mem_union_right _ hh)) a
  exact (hu.mul_left hx).sub_left (hx.mul_left hu)

def neighbors (S : Finset (Cell L)) := S.biUnion fun p => Propagation.cells p 1

theorem neighbor_bound (S : Finset (Cell L)) : (neighbors S).card ≤ S.card * 16 := by
  apply (Finset.card_biUnion_le).trans
  exact (Finset.sum_le_card_nsmul _ _ 16 fun p _ => cells_card p 1).trans_eq (by simp)

set_option maxHeartbeats 500000 in
theorem OnCells.off (h : OnCells S X) (hy : Local (p,false) 1 Y) (hp : p ∉ neighbors S) :
    bracket Y X = 0 := by
  have hh : Commute Y X := by
    refine Pauli.disjoint (ι := Site L) (A := Y) (B := X) (Propagation.region p 1)
      (fun i hi => hy i.1 (lt_of_not_ge (mt region_mem.mpr hi)) (if i.2 then 2 else 0)) ?_
    intro j hj
    have hv : j.1.1 ∉ S := by
      intro hm
      apply hp
      exact Finset.mem_biUnion.mpr ⟨j.1.1,hm,cells_mem.mpr (by
        rw [rad_symm]; exact region_mem.mp hj)⟩
    exact h j.1 hv (if (!j.2) then 2 else 0)
  rw [bracket,hh.eq,sub_self]

theorem OnCells.split (h : OnCells S X) (Q : Input) :
    bracket (Q.H L) X =
      ∑ p ∈ neighbors S, bracket (Propagation.center Q.K Q.J Q.h Q.κ p) X := by
  rw [interaction]
  have he (V : Cell L → Obs L) :
      bracket (∑ p, V p) X = ∑ p, bracket (V p) X := by
    simp only [bracket,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [he]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun p _ hp =>
    h.off (center_piece _ _ _ _ _).loc hp)).symm

theorem increase (h : S.card ≤ 16*m) (p : Cell L) :
    (S ∪ Propagation.cells p 1).card ≤ 16*(m+1) := by
  apply (Finset.card_union_le _ _).trans
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add h (cells_card p 1)

end GNS
end Kitaev
