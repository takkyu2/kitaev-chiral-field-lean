module

public import Chiral.PhysicalLimit

/-!
# The local commutator with the infinite microscopic interaction
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Frequency Scale Thermal Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {M : Drive} {j k n : ℕ} {g t u c b ε : ℝ}
variable {R H : Obs L} {D F : Frame (Space L)}
open PlaneSpin WeakSpin Schedule
variable {Q : Input} {C q r τ a x y κ : ℝ} {l : List Letter}
variable {X Y : Expr}

theorem interaction (Q : Input) (L : ℕ) [NeZero L] :
    Q.H L = ∑ p : Cell L, Propagation.center Q.K Q.J Q.h Q.κ p := by
  simp only [Input.H,spinH,Kitaev.H,chirality,Propagation.center,Site,Fintype.sum_prod_type,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.smul_sum]

theorem commutator (Q : Input) (t : View) (ht : t.flip = false)
    (hl : 2*(X.span+1) < t.side) :
    (derivation Q X).eval t = bracket (Q.H t.side) (X.eval t) := by
  rw [derivation,Expr.eval_comm,Expr.eval_many]
  simp only [cellTerm,Expr.eval_cell t ht]
  rw [← cells_reindex t ht hl,interaction]
  have he (S : Finset (Cell t.side)) :
      bracket (∑ p ∈ S, Propagation.center Q.K Q.J Q.h Q.κ p) (X.eval t) =
        ∑ p ∈ S, bracket (Propagation.center Q.K Q.J Q.h Q.κ p) (X.eval t) := by
    simp only [bracket,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [he,he]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  have hn : X.span + 1 < rad t.center p := lt_of_not_ge (mt cells_mem.mpr hp)
  have hh := (X.supported t).far (center_piece Q.K Q.J Q.h Q.κ p).loc hn
  rw [bracket,hh.eq,sub_self]

theorem large_commutator (Q : Input) (X : Expr) :
    ∀ᶠ w in readings Q, (derivation Q X).eval w.t = bracket (Q.H w.t.side) (X.eval w.t) := by
  filter_upwards [(grows Q).eventually (eventually_gt_atTop (2*(X.span+1)))] with w hw
  exact commutator Q w.t w.front hw

end SpinLimit
end Kitaev
