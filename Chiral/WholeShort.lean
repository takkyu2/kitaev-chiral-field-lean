module

public import Chiral.WholeLoops

/-!
# Shortening the circuit to the fixed signed coordinate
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

variable {z : ℤ}

omit [NeZero L] in
theorem nonneg_coord (hn : ¬ z < 0) (hz : z.natAbs < L) :
    (z:ZMod L).val = z.natAbs := by
  have h : (z : ZMod L) = ↑z.natAbs := by
    rw [← Int.cast_natCast,show (z.natAbs:ℤ) = z by omega]
  rw [h,ZMod.val_natCast_of_lt hz]

theorem neg_coord (hn : z < 0) (hz : z.natAbs < L) :
    (z:ZMod L).val + z.natAbs = L := by
  have hh : (z:ZMod L) = -↑z.natAbs := by
    rw [← Int.cast_natCast,← Int.cast_neg,show -(z.natAbs:ℤ) = z by omega]
  have hv : (z.natAbs : ZMod L) ≠ 0 := by
    intro he
    have := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hz,ZMod.val_zero] at this
    omega
  have : NeZero (z.natAbs:ZMod L) := ⟨hv⟩
  rw [hh,ZMod.val_neg_of_ne_zero,ZMod.val_natCast_of_lt hz]
  omega

def short (p : Cell L) (a : Bool) (z : ℤ) :=
  if z < 0 then star (around (p + lineCell L a (z : ZMod L).val) a z.natAbs)
  else around p a z.natAbs

theorem short_eq (p : Cell L) (a : Bool) (hz : z.natAbs < L) :
    lap p a z * around p a (z:ZMod L).val = short p a z := by
  unfold lap short
  split
  next hn =>
    have he := turn_add p a (z:ZMod L).val z.natAbs
    rw [neg_coord hn hz] at he
    have hu := (turn_path (p + lineCell L a (z:ZMod L).val) a z.natAbs).unit.2
    have hh := congrArg (fun T => T * star
        (around (p + lineCell L a (z:ZMod L).val) a z.natAbs)) he
    rw [mul_assoc,hu,mul_one] at hh
    rw [← hh,← mul_assoc,(full_path p a).loop.sq,one_mul]
  next hn => rw [nonneg_coord hn hz,one_mul]

def point (L : ℕ) (p : PlaneSpin.Tile) : Cell L := (p.1,p.2)
def shortWire (L : ℕ) [NeZero L] (p : PlaneSpin.Tile) : Obs L :=
  short 0 false p.1 * short ((p.1:ZMod L),0) true p.2

theorem wire_eq (h : PlaneSpin.size i.1 < L) :
    loops L i * wire (point L i.1) = shortWire L i.1 := by
  obtain ⟨hx,hy⟩ := max_lt_iff.mp h
  have hc := (lap_path ((i.1.1:ZMod L),0) true i.1.2).comm
    (turn_path 0 false (i.1.1:ZMod L).val)
  rw [loops,wire,point,hc.mul_mul_mul_comm,short_eq _ _ hx,short_eq _ _ hy]
  rfl

theorem leg_eq (h : PlaneSpin.size i.1 < L) :
    leg L i = if i.2 = 0 then shortWire L i.1
      else Complex.I • (shortWire L i.1 * az (point L i.1)) := by
  rw [leg,← wire_eq h,site,Effective.side]
  split
  · rfl
  change _ * (Complex.I • (wire (point L i.1) * _)) = _
  rw [Matrix.mul_smul,mul_assoc]
  rfl

end BulkCAR
end Kitaev
