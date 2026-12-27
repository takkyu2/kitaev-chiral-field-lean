module

public import Chiral.LocalTail
public import Chiral.Collect

/-!
# Exact filtered conjugation and a Hermitian remainder at each centre
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {T S : Obs L → Obs L} {d e g z : ℝ}

variable {U : Obs L} {F : Frame (Space L)} {G D : Cell L → Obs L}

def remainder (U X Y : Obs L) :=
  tail U (bracket X U) 0 + tail U (bracket (Y-X) U) 1

theorem remainder_herm (hu : star U = -U) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    (remainder U X Y).IsHermitian :=
  (tail_symm hu (bracket_symm hu hx) _).add (tail_symm hu (bracket_symm hu (hy.sub hx)) _)

theorem exact_step (he : X + bracket A U = Y) :
    flow U 1 (A+X) = A+Y+remainder U X Y := by
  have hd : bracket A U = Y-X := by rw [← he]; abel
  rw [flow_add,duhamel U A,tail_step,duhamel U X,hd,remainder]
  norm_num
  abel

theorem step_sum (he : (∑ q, G q) + bracket A U = ∑ q, D q) :
    flow U 1 (A+∑ q, G q) = A+∑ q, (D q + remainder U (G q) (D q)) := by
  rw [exact_step he,Finset.sum_add_distrib,add_assoc]
  simp only [remainder,Finset.sum_add_distrib,bracket,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib,tail_sum]

theorem step_filter (ha : A.IsHermitian) (ht : Diagonalizes A F) (g : ℝ) (G : Cell L → Obs L) :
    let U := generator A F g (∑ q, G q)
    let D := fun q => channel A F g (G q)
    flow U 1 (A+∑ q, G q) = A+∑ q, (D q + remainder U (G q) (D q)) := by
  apply step_sum
  rw [commutator_equation ha ht,channel,act_sum]
  rfl

theorem remainder_cost (hB : 0 < B) (hc : 1 ≤ c) (hw : watchPrice (n+m+8) ≤ c)
    (hh : c*B ≤ v) (hv : (c*B)^(m+8) ≤ v^m)
    (hu : star U = -U) (hs : Small B (n+m+8+4+6) U b) (hb : B^2*b ≤ 1)
    (hx : Envelope p (n+4) X a B) (hy : Envelope p (n+4) Y d B) :
    Envelope p n (remainder U X Y) (2*cutCost n m*bracketCost n*B^2*(2*a+d)*b) v := by
  have he := (tail_bilinear hB hc hw hh hv hu hs hb hx 0).add
    (tail_bilinear hB hc hw hh hv hu hs hb (hy.sub hx) 1)
  exact he.mono (by have := (show 0 ≤ c*B by positivity).trans hh; assumption) (le_of_eq (by ring)) le_rfl

end Scale
end Kitaev
