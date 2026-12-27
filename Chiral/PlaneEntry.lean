module

public import Chiral.PlaneHop

/-!
# One-particle hopping in the oriented plane coordinates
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


omit [NeZero L] in
theorem link_sq (g : Gauge L) (r : Cell L) (a : Axis) : linkField g r a*linkField g r a = 1 := by
  unfold linkField
  split <;> simp [sg_mul,show sg false = 1 from rfl]

theorem backwards (hl : Even L) (hg : nflux g = 0) (c : Cell L) (r : Tile) (a : Axis) :
    thread g c r * linkField g (c + delta L r - offset L a) a = thread g c (r-shift a) := by
  have he := thread_link hl hg c (r-shift a) a
  rw [sub_add_cancel,show delta L (r-shift a) = delta L r-offset L a by
    rw [← delta_shift]; simp [delta],← add_sub_assoc] at he
  rw [he,mul_assoc,link_sq,mul_one]

theorem View.hop_sign (hl : Even t.side) (hg : nflux k = 0) (i : Strip) (a : Axis) :
    t.align k i * colorSign (t.site i).2 * linkField k (Coupled.foot (t.site i) a) a =
      colorSign i.2 * t.align k (along i a) := by
  rcases i with ⟨r,b⟩
  have hp : -(r+shift a) = -r-shift a := by abel
  have hq : -(r-shift a) = -r+shift a := by abel
  cases h : t.flip <;> cases b <;>
    simp only [View.align,View.sign,View.site,View.point_eq,View.signed,h,
      Bool.false_eq_true,Bool.false_and,Bool.true_and,Bool.false_xor,Bool.true_xor,
      Bool.not_false,Bool.not_true,ite_true,ite_false,Coupled.foot,along,colorSign,hp,hq,
      one_mul,neg_mul,mul_neg,mul_one] <;>
    first | exact (thread_link hl hg _ _ _).symm |
      (rw [backwards hl hg]) | (rw [thread_link hl hg])

def entry (t : View) (k : Gauge t.side) (A : Op (Pin t.side)) (i j : Strip) :=
  t.align k i*A (t.pin i) (t.pin j)*t.align k j

theorem hop_row (hl : Even t.side) (hg : nflux k = 0)
    (i j : Strip) (A : Op (Pin t.side)) (a : Axis) :
    entry t k (hop k a * A) i j = Complex.I*colorSign i.2*entry t k A (along i a) j := by
  rw [entry,entry,View.pin,View.pin,View.pin,hop_apply,View.next]
  linear_combination Complex.I * A (Wick.point (nbr (t.site i) a)) (Wick.point (t.site j)) *
    t.align k j * View.hop_sign hl hg i a

end PlaneSpin
end Kitaev
