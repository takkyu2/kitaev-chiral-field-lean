module

public import Chiral.ShiftReading

/-!
# One representative per cell with the correct periodic distance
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

/-- The representatives on an even side are −L/2,…,L/2−1.
Keeping the negative edge once is important in the Fourier sum. -/
def interval (L : ℕ) := Finset.Ico (-(↑(L/2):ℤ)) (↑((L+1)/2):ℤ)

def chart (L : ℕ) := interval L ×ˢ interval L

theorem chart_card (L : ℕ) : (chart L).card = L*L := by
  have hh : (interval L).card = L := by rw [interval,Int.card_Ico]; omega
  rw [chart,Finset.card_product,hh]

theorem chart_radius {L : ℕ} {p : Tile} (h : p ∈ chart L) : 2*size p ≤ L := by
  simp only [chart,interval,Finset.mem_product,Finset.mem_Ico] at h
  unfold size
  omega

theorem chart_inside {L : ℕ} {p : Tile} (h : 2*size p < L) : p ∈ chart L := by
  simp only [chart,interval,Finset.mem_product,Finset.mem_Ico]
  unfold size at h
  omega

variable {L : ℕ} [NeZero L]

theorem half_axis (x : ZMod L) (u : ℤ) (hu : 2*u.natAbs ≤ L) :
    ringDist x (x+u) = u.natAbs := by
  have hL := NeZero.pos L
  suffices ∀ n : ℕ, 2*n ≤ L → min (-(n:ZMod L)).val (n:ZMod L).val = n by
    rw [ringDist,add_sub_cancel_left,show x-(x+(u:ZMod L)) = -(u:ZMod L) by abel]
    rcases le_total 0 u with h|h
    · have ht := this u.natAbs hu
      rwa [← Int.cast_natCast,show (u.natAbs:ℤ) = u by omega] at ht
    have ht := this u.natAbs hu
    rwa [← Int.cast_natCast,show (u.natAbs:ℤ) = -u by omega,Int.cast_neg,neg_neg,min_comm] at ht
  intro n hn
  by_cases hz : n = 0
  · simp [hz]
  have he := ZMod.val_natCast_of_lt (by omega : n < L)
  have hv : (n:ZMod L) ≠ 0 := fun h => hz (by rw [h,ZMod.val_zero] at he; exact he.symm)
  have : NeZero (n:ZMod L) := ⟨hv⟩
  rw [ZMod.val_neg_of_ne_zero,he]
  omega

theorem edge_distance (t : View) (hf : t.flip = false) {p : Tile} (hp : p ∈ chart t.side) :
    separation (t.point 0,false) (t.point p,false) = size p := by
  have hs := chart_radius hp
  unfold size at hs
  simp only [separation,View.point,hf,Bool.false_eq_true,ite_false,Prod.fst_zero,Prod.snd_zero,
    Int.cast_zero,Prod.fst_add,Prod.snd_add,add_zero]
  exact congrArg₂ max (half_axis t.center.1 p.1 (by omega))
    (half_axis t.center.2 p.2 (by omega))

end Clustering
end Kitaev
