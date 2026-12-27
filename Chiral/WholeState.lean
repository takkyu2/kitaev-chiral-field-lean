module

public import Chiral.WholeEndpoint
public import Chiral.WholeWick

/-!
# Limit of arbitrary transported moments on a common cofinal sequence
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

open Continuation Bloch
variable {x y m M e : ℝ} {K : Triple} {U : Stream T} {d : ℕ → ℝ}

theorem Endpoint.expect (hu : Endpoint x y m K U d) (hw : FullWick Q x y m K)
    (l : List Label) :
    Tendsto (fun n => mean (T.sample n).R (observed (U n) l)) cofinal
      (𝓝 (QuasiFree.wick (pairing (occupied x y m)) l)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [T.out.eventually (hw l _ (half_pos hε))] with n hn
  obtain ⟨A,hA,hU,he⟩ := hu n
  have hd : Diagonalizes (homotopy Q x y m K (T.L n) 1) (T.sample n).F :=
    he.symm ▸ (T.sample n).diag
  rw [dist_eq_norm,hU]
  exact (hn (T.sample n).even A d hA 1 _ _ hd (T.sample n).state).trans_lt (half_lt_self hε)

end BulkCAR
end Kitaev
