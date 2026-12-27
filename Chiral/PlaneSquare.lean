module

public import Chiral.EchoJet
public import Chiral.WaveResponse

/-!
# Integer boxes and the actual unwrapped nodal coordinates on a torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

theorem mem_box (q : Tile) : q ∈ box r ↔ size q ≤ r := by
  simp only [box,Finset.mem_product,Finset.mem_Icc,size,max_le_iff]
  omega

theorem box_card (r : ℕ) : ((box r).card:ℝ) ≤ 4*((r:ℝ)+1)^2 := by
  have h : (Finset.Icc (-(r:ℤ)) r).card = 2*r+1 := by rw [Int.card_Icc]; omega
  rw [box,Finset.card_product,h]
  push_cast
  nlinarith

theorem box_le (h : r ≤ n) : box r ⊆ box n := fun q hq =>
  (mem_box q).mpr (((mem_box q).mp hq).trans h)

omit [NeZero L] in
theorem cast_offset (h : 2*r < L) (x : ZMod L) (u : ℤ) (hu : u.natAbs ≤ r) :
    (Soft.offset x (x+u) r : ℤ) = u+r := by
  have hh : x+(u:ZMod L)-(x-r) = (((u+r).toNat:ℕ):ZMod L) := by
    rw [← Int.cast_natCast (R := ZMod L) (u+r).toNat,Int.toNat_of_nonneg (by omega : 0 ≤ u+r),Int.cast_add,Int.cast_natCast]
    abel
  rw [Soft.offset,hh,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  omega

def unwrap (p v : Cell L) (r : ℕ) : Tile :=
  (((Soft.off p v r).1:ℤ)-r,((Soft.off p v r).2:ℤ)-r)

theorem unwrap_back (p v : Cell L) (r : ℕ) : p + delta L (unwrap p v r) = v := by
  have he := Soft.from_start p v r
  rw [unwrap,delta]
  push_cast
  conv_rhs => rw [he]
  rw [Soft.start]
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

theorem unwrap_size {p v : Cell L} (hr : rad p v ≤ r) : size (unwrap p v r) ≤ r := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp hr
  have hp := Soft.offset_le hx
  have hq := Soft.offset_le hy
  simp only [size,unwrap,Soft.off,max_le_iff]
  omega

omit [NeZero L] in
theorem unwrap_delta (h : 2*r < L) (p : Cell L) (hq : size q ≤ r) :
    unwrap p (p + delta L q) r = q := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp hq
  simp only [unwrap,Soft.off,delta,Prod.fst_add,Prod.snd_add,cast_offset h _ _ hx,
    cast_offset h _ _ hy,add_sub_cancel_right,Prod.mk.eta]

theorem rad_delta (h : 2*r < L) (p : Cell L) (hq : size q ≤ r) :
    rad p (p+delta L q) = size q := by
  have hu : rad p (p+delta L q) ≤ size q := max_le_max (cast_dist _ _) (cast_dist _ _)
  apply le_antisymm hu
  have ht := unwrap_size (le_refl (rad p (p+delta L q)))
  have hi : unwrap p (p+delta L q) (rad p (p+delta L q)) = q := by
    have hs := (ht.trans hu).trans hq
    conv_rhs => rw [← unwrap_delta h p hq,← unwrap_back p (p+delta L q) (rad p (p+delta L q))]
    exact (unwrap_delta h p hs).symm
  rwa [hi] at ht

theorem View.radius (t : View) (h : 2*r < t.side) (hq : size q ≤ r) :
    rad t.center (t.point q) = size q := by
  have he : size (t.signed q) = size q := by unfold signed; split <;> simp [size]
  rw [t.point_eq,rad_delta h _ (he.trans_le hq),he]

end PlaneSpin
end Kitaev
