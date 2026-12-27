module

public import Chiral.PlaneOrient

/-!
# The one-particle row recursion on signed lattice coordinates
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}


def colorSign (u : Bool) : ℂ := if u then -1 else 1
def along (i : Strip) (a : Axis) : Strip :=
  (if i.2 then i.1-shift a else i.1+shift a,!i.2)

def linkField (g : Gauge L) (p : Cell L) (a : Axis) :=
  if a = 2 then (1:ℂ) else sg (g (p,decide (a = 1)))

omit [NeZero L] in
theorem link_eq (g : Gauge L) (a : Axis) :
    hop g a = Matter.link (of fun p q : Cell L =>
      if q = p+offset L a then linkField g p a else 0) := by
  fin_cases a
  · rfl
  · rfl
  change Matter.link 1 = Matter.link _
  congr 1
  ext p q
  rw [Matrix.one_apply]
  simp [offset,linkField,eq_comm,show ((0:ZMod L),(0:ZMod L)) = (0:Cell L) from rfl]

omit [NeZero L] in
theorem hop_entry (g : Gauge L) (i : Site L) (a : Axis) (j : Pin L) :
    hop g a (Wick.point i) j = if j = Wick.point (nbr i a) then
      Complex.I * colorSign i.2 * linkField g (Coupled.foot i a) a else 0 := by
  rw [link_eq]
  have he (p : Cell L) : star (linkField g p a) = linkField g p a := by
    unfold linkField; split <;> simp [sg_star]
  rcases i with ⟨r,u⟩
  have ht : star Complex.I = -Complex.I := Complex.conj_I
  cases u <;> cases j <;>
    simp [Matter.link,Wick.point,colorSign,nbr,Coupled.foot,Matrix.star_apply,he,ht,apply_ite star]
  simp only [eq_sub_iff_add_eq]
  rename_i q
  by_cases h : r = q + offset L a
  · rw [h,add_sub_cancel_right]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem hop_apply (g : Gauge L) (i : Site L) (a : Axis) (A : Op (Pin L)) (j : Pin L) :
    (hop g a * A) (Wick.point i) j =
      Complex.I * colorSign i.2 * linkField g (Coupled.foot i a) a * A (Wick.point (nbr i a)) j := by
  simp only [Matrix.mul_apply,hop_entry,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem thread_link (hl : Even L) (hg : nflux g = 0) (c : Cell L) (p : Tile) (a : Axis) :
    thread g c (p+shift a) = thread g c p * linkField g (c+delta L p) a := by
  fin_cases a
  · exact thread_step hl hg c p false
  · exact thread_step hl hg c p true
  simp [linkField,shift,show ((0:ℤ),(0:ℤ)) = (0:Tile) from rfl]

theorem View.next (t : View) (i : Strip) (a : Axis) :
    t.site (along i a) = nbr (t.site i) a := by
  rcases i with ⟨r,b⟩
  cases b
  · exact t.neighbor r a
  have ht := t.neighbor (r-shift a) a
  rw [sub_add_cancel] at ht
  rw [ht,Wick.neighbor_neighbor]
  rfl

end PlaneSpin
end Kitaev
