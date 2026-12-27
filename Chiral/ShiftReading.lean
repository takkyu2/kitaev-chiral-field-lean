module

public import Chiral.ShiftWords
public import Chiral.PlaneSquare

/-!
# Recentring a reading and comparing plane distances
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Filter Topology PlaneSpin SpinLimit WeakSpin Claim BulkCAR Paths
open scoped MatrixOrder

variable {Q : Input} {M e a F : ℝ} {X Y : Expr} {p q : Tile}

theorem based_point (t : View) (p q : Tile) : (based t p).point q = t.point (p+q) := by
  exact congrArg Prod.fst (translated_site t p (q,false))

/-- A fixed displacement eventually has its true (sup) distance on every torus. -/
theorem tile_dist (t : View) (p q : Tile) (h : 2*size (q-p) < t.side) :
    separation (t.point p,false) (t.point q,false) = size (q-p) := by
  have hd := (based t p).radius h (le_refl (size (q-p)))
  rw [based_point,show p+(q-p) = q by abel] at hd
  exact hd

def shiftRead (p : Tile) (w : Reading Q) : Reading Q :=
  ⟨based w.t p,w.front,w.big,w.even,w.F,w.R,w.diag,w.state⟩

theorem shift_meas (p : Tile) (X : Expr) (w : Reading Q) :
    meas (translate p X) w = meas X (shiftRead p w) := by
  rw [meas,translated_eval]
  rfl

theorem shift_tendsto (p : Tile) (Q : Input) :
    Tendsto (shiftRead p) (readings Q) (readings Q) := by
  rw [readings,tendsto_comap_iff]
  exact tendsto_comap

end Clustering
end Kitaev
