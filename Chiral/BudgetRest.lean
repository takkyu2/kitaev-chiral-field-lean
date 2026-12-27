module

public import Chiral.Ready

/-!
# The quadratic error in terms of the input strength alone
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

variable {F : Frame (Space L)} {l D N : ℕ} {U : Obs L}

structure TailStep (n m B : ℕ) (c v : ℝ) : Prop where
  pos : 0 < B
  one : 1 ≤ c
  short : watchPrice (n+m+8) ≤ c
  cut : cutCost n m ≤ c
  br : bracketCost n ≤ c
  longer : c*B ≤ v
  slack : (c*B)^(m+8) ≤ v^m

theorem TailStep.bound (h : TailStep n m B c v) (ha : 0 ≤ a) (hg : 0 < g) :
    2*cutCost n m*bracketCost n*B^2*(2*(2*a)+2*(c*a))*(c*a/g) ≤ 12*c^4*B^2*a^2/g := by
  have hc := h.one
  have hb := bracketCost_nn n
  have hd := cutCost_two n m
  have he : 2*(2*a)+2*(c*a) ≤ 6*c*a := by
    linarith only [le_mul_of_one_le_left ha hc]
  calc
    _ ≤ 2*c*c*B^2*(6*c*a)*(c*a/g) := by
      have := h.cut
      have := h.br
      gcongr
    _ = _ := by ring

theorem TailStep.rest (h : TailStep n m B c v) (hg : 0 < g)
    (hu : star U = -U) (hs : Small B (n+m+8+4+6) U (c*a/g)) (hb : B^2*(c*a) ≤ g)
    (hx : Envelope p (n+m+8+4+6) X a B) (hy : Envelope p (n+m+8+4+6) Y (c*a) B) :
    Envelope p n (remainder U X Y) (12*c^4*B^2*a^2/g) v := by
  have hc := h.one
  have hv := (show 0 ≤ c*B by positivity).trans h.longer
  have hb' : B^2*(c*a/g) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ hg,one_mul]; exact hb
  exact (remainder_cost h.pos hc h.short h.longer h.slack hu hs hb'
    (hx.sharpen (by positivity) (by omega : n+4 ≤ n+m+8+4+6))
    (hy.sharpen (by positivity) (by omega))).mono hv (h.bound hx.nn hg) le_rfl

variable {G : Cell L → Obs L}

theorem sum_herm (h : ∀ q, (G q).IsHermitian) : (∑ q, G q).IsHermitian := by
  change star _ = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun q _ => (h q).star_eq

theorem Ready.sum_anti (h : Ready A n g B c) (hf : Diagonalizes A F)
    (hG : ∀ q, Envelope q n (G q) a B) :
    Small B n (generator A F g (∑ q, G q)) (c*a/g) := by
  refine ⟨fun q => generator A F g (G q),?_,fun q => h.anti hf (hG q)⟩
  rw [generator,act_sum]
  rfl

theorem TailStep.apply (h : TailStep n m B c v) (ha : A.IsHermitian)
    (hf : Diagonalizes A F) (hg : 0 < g) (hr : Ready A (n+m+8+4+6) g B c)
    (hb : B^2*(c*a) ≤ g) (hh : ∀ q, (G q).IsHermitian)
    (he : ∀ q, Envelope q (n+m+8+4+6) (G q) a B) :
    ∃ (U : Obs L) (R : Cell L → Obs L), star U = -U ∧ (∀ q, (R q).IsHermitian) ∧
      (∀ q, Envelope q n (R q) (12*c^4*B^2*a^2/g) v) ∧
      flow U 1 (A+∑ q, G q) = A+∑ q, (channel A F g (G q) + R q) := by
  let U := generator A F g (∑ q, G q)
  have hu : star U = -U := generator_skew A F g (sum_herm hh)
  exact ⟨U,fun q => remainder U (G q) (channel A F g (G q)),hu,
    fun q => remainder_herm hu (hh q) (channel_herm _ _ _ (hh q)),
    fun q => h.rest hg hu (hr.sum_anti hf he) hb (he q) (hr.low hf (he q)),
    step_filter ha hf g G⟩

end Scale
end Kitaev
