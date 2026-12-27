module

public import Chiral.TimedTransfer
public import Chiral.MovingFrame

/-!
# Update a propagation bound after adding an interaction layer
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

theorem Reach.down (h : Reach T n d) (hn : m ≤ n) (hd : 0 ≤ d) : Reach T m d := by
  refine ⟨h.iso,h.norm,?_⟩
  intro p s r X hl hr
  rcases le_total (width s r) d with he|he
  · simpa only [h.norm] using inside (T X) p s r m he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hw := width_pos s r
  apply le_of_mul_le_mul_right _ (by positivity : 0 < width s r ^ k)
  rw [mul_assoc,← pow_add]
  apply (h.tail hl hr).trans
  rw [pow_add,← mul_assoc]; gcongr

theorem Timed.next (h : Timed A n d e) (hn : 1 ≤ n) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 1 ≤ u) (hs : e ≤ u*g) (hc : 1 ≤ c) (hp : 6*u ≤ c^n)
    (hb : 3*u*c*d ≤ v) : Timed A n v g := by
  intro t ht
  have hh := h.long hn hd he hu hs hc hp t
  rw [elapsed,max_eq_left ht,one_pow,mul_one] at hh
  exact hh.mono (by positivity) hb

theorem Travels.small (h : Travels A n g B c) (hy : Small B n Y b) (ht : g*|t| ≤ 1) :
    Small B n ((-Complex.I) • evolve A (-t) Y) (c*b) := by
  obtain ⟨G,rfl,hG⟩ := hy
  refine ⟨fun q => (-Complex.I) • evolve A (-t) (G q),?_,?_⟩
  · simp only [evolve,flow,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  intro q
  have hh := (h.short (hG q) (t := -t) (by rwa [abs_neg])).smul (-Complex.I)
  rwa [norm_neg,Complex.norm_I,one_mul] at hh

theorem Timed.add (ha : A.IsHermitian) (hy : Y.IsHermitian) (h : Timed A n (u*B) g)
    (hn : 1 ≤ n) (hB : 0 < B) (hu : 1 ≤ u) (hw : watchPrice n ≤ u)
    (hv : Travels A (n+4+6) g B c) (hs : Small B (n+4+6) Y b)
    (hg : 0 ≤ g) (hp : B^2*(c*b) ≤ g) :
    Timed (A+Y) n (8*(u*B)) g := by
  intro t ht
  have hh := moving_spin ha hy
  have hm := Reach.motion (t := t) (b := c*b) hh hn hB hu hw
    (fun r hr => hv.small hs ((mul_le_mul_of_nonneg_left hr hg).trans ht))
    ((mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans ht)
  have hz := (h _ ht).compose hm hn (by positivity)
  rw [show evolve (A+Y) t = evolve A t ∘ dress
    (star (moving ((-Complex.I) • A) ((-Complex.I) • Y) t)) by funext X; exact moving_full ha hy t X]
  exact hz

end Scale
end Kitaev
