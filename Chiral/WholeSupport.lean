module

public import Chiral.WholeShort
public import Chiral.Layers

/-!
# Support of each signed leg within its Manhattan length
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

theorem loc_edge {q : Cell L} {n : ℕ} (h : rad q p ≤ n) (h' : rad q (p+step a) ≤ n) :
    Local (q,false) n (link p a) := by
  exact ((Local.single _ _ h).mul (Local.single _ _ h')).mul
    ((Local.single _ _ h').mul (Local.single _ _ h'))

theorem loc_left (p : Cell L) (a : Bool) (n : ℕ) :
    Local (p,false) n (around p a n) := by
  induction n with
  | zero => exact fun _ _ _ => Commute.one_left _
  | succ n ih =>
    rw [turn_succ]
    have hd (k : ℕ) : rad p (p+lineCell L a k) ≤ k := by
      induction k with
      | zero =>
        have he : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
        simp [he]
      | succ k hk =>
        rw [line_succ,← add_assoc]
        exact (rad_triangle _ (p+lineCell L a k) _).trans (Nat.add_le_add hk (rad_step _ _))
    refine (ih.move (by simp)).mul (loc_edge ((hd n).trans (Nat.le_succ _)) ?_)
    rw [add_assoc,← line_succ]
    exact hd _

theorem loc_right (p : Cell L) (a : Bool) (n : ℕ) :
    Local (p+lineCell L a n,false) n (around p a n) := by
  induction n with
  | zero => exact fun _ _ _ => Commute.one_left _
  | succ n ih =>
    rw [turn_succ,line_succ,← add_assoc]
    have hd := rad_step (p+lineCell L a n) a
    rw [rad_symm] at hd
    exact (ih.move (show rad (p+lineCell L a n + step a) (p+lineCell L a n) + n ≤ n+1 by omega)).mul
      (loc_edge (hd.trans (by omega)) (by simp))

theorem short_local (p : Cell L) (a : Bool) (z : ℤ) (h : z.natAbs < L) :
    Local (p,false) z.natAbs (short p a z) := by
  unfold short
  split
  next hn =>
    have ht := loc_right (p+lineCell L a (z:ZMod L).val) a z.natAbs
    have he : lineCell L a (z:ZMod L).val + lineCell L a z.natAbs = 0 := by
      have hv := congrArg (fun k : ℕ => (k:ZMod L)) (neg_coord hn h)
      rw [Nat.cast_add,ZMod.natCast_self] at hv
      cases a <;> simp only [lineCell,ite_true,Bool.false_eq_true,ite_false] <;>
        apply Prod.ext <;> first | exact hv | exact zero_add _
    rw [add_assoc,he,add_zero] at ht
    intro j hj b
    change star _ * _ = _ * star _
    simpa only [star_mul,(σ_hermitian j b).isSelfAdjoint.star_eq] using
      congrArg star (ht j hj b).eq.symm
  exact loc_left _ _ _

omit [NeZero L] in
theorem axis_distance (z : ℤ) :
    ringDist 0 (z:ZMod L) ≤ z.natAbs := by
  unfold ringDist
  rw [zero_sub,sub_zero]
  rcases le_total 0 z with h|h
  · apply min_le_of_right_le
    have hv : (z : ZMod L) = ↑z.natAbs := by
      rw [← Int.cast_natCast,show (z.natAbs:ℤ) = z by omega]
    rw [hv,ZMod.val_natCast]
    exact Nat.mod_le _ _
  apply min_le_of_left_le
  have hv : -(z : ZMod L) = ↑z.natAbs := by
    rw [← Int.cast_neg,← Int.cast_natCast,show (z.natAbs:ℤ) = -z by omega]
  rw [hv,ZMod.val_natCast]
  exact Nat.mod_le _ _

theorem loc_leg (h : PlaneSpin.size i.1 < L) :
    Local (0,false) (extent i) (leg L i) := by
  obtain ⟨hx,hy⟩ := max_lt_iff.mp h
  have hr : rad (0:Cell L) ((i.1.1:ZMod L),0) ≤ i.1.1.natAbs :=
    max_le (axis_distance _) (by simp [ringDist])
  have hw : Local ((0:Cell L),false) (extent i) (shortWire L i.1) :=
    ((short_local 0 false i.1.1 hx).move (by simp [extent])).mul
      ((short_local ((i.1.1:ZMod L),0) true i.1.2 hy).move (Nat.add_le_add hr le_rfl))
  have hd : rad (0:Cell L) (point L i.1) ≤ extent i :=
    max_le ((axis_distance _).trans (Nat.le_add_right _ _))
      ((axis_distance _).trans (Nat.le_add_left _ _))
  rw [leg_eq h]
  split
  · exact hw
  have hb : Local (0,false) (extent i) (az (point L i.1)) :=
    (Local.single _ _ hd).mul (Local.single _ _ hd)
  exact fun j hj a => ((hw.mul hb) _ hj a).smul_left _

end BulkCAR
end Kitaev
