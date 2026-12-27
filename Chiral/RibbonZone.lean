module

public import Chiral.RibbonTrace
public import Chiral.VacLocal

/-!
# Spin support on a periodic strip and along its transverse cuts
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

/-- The coordinate a is transverse to the strip. -/
def width (a : Bool) (p q : Cell L) := ringDist (coord a p) (coord a q)
def strip (a : Bool) (p : Cell L) (r : ℕ) : Finset (Site L) :=
  Finset.univ.filter (fun i => width a p i.1 ≤ r)

def Supported (a : Bool) (p : Cell L) (r : ℕ) (X : Obs L) := X ∈ exterior (strip a p r)ᶜ

@[simp] theorem in_strip (i : Site L) : i ∈ strip a p r ↔ width a p i.1 ≤ r := by
  simp [strip]

omit [NeZero L] in
theorem width_symm (a : Bool) (p q : Cell L) : width a p q = width a q p :=
  ringDist_symm _ _

omit [NeZero L] in
theorem width_self (a : Bool) (p : Cell L) : width a p p = 0 := by simp [width,ringDist]

theorem width_tri (a : Bool) (p q u : Cell L) :
    width a p u ≤ width a p q + width a q u := ringDist_triangle _ _ _

omit [NeZero L] in
theorem width_le (a : Bool) (p q : Cell L) : width a p q ≤ rad p q := by
  cases a <;> simp [width,coord,rad]

theorem width_far (hL : 2 ≤ L) (a : Bool) (p : Cell L) : width a p (far p) = L/2 := by
  cases a <;> simp [width,coord,far,ringDist_opposite hL]

omit [NeZero L] in
theorem along (b : Bool) (p q : Cell L) (n : ℕ) :
    width b p (q + lineCell L (!b) n) = width b p q := by
  cases b <;> simp [width,coord,lineCell]

omit [NeZero L] in
theorem across (a : Bool) (p : Cell L) (n : ℕ) :
    width a p (p+lineCell L a n) ≤ n := by
  unfold width ringDist
  apply (min_le_right _ _).trans
  cases a <;> simp [lineCell,coord,ZMod.val_natCast,Nat.mod_le]

omit [NeZero L] in
theorem line_off (hp : 0 < width a p q) : dualLine (q-p) a = 0 := by
  have he : coord a q ≠ coord a p := by
    intro hh
    simp [width,hh,ringDist] at hp
  cases a <;> simp [dualLine,δ,coord,sub_eq_zero] at he ⊢ <;> exact he

theorem ext_z (h : X ∈ exterior (strip a p r)) (hq : width a p q ≤ r) :
    Commute (az q) X :=
  ((h (q,false) ((in_strip _).mpr hq) 2).mul_right (h (q,true) ((in_strip _).mpr hq) 2)).symm

theorem ext_link (h : X ∈ exterior (strip a p r)) (b : Bool) (hu : width a p u ≤ r)
    (hv : width a p (u+step b) ≤ r) : Commute (link u b) X :=
  ((h (u,false) ((in_strip _).mpr hu) _).symm.mul_left
    (h (u+step b,true) ((in_strip _).mpr hv) _).symm).mul_left (ext_z h hv)

end Ribbon
end Kitaev
