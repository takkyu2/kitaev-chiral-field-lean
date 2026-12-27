module

public import Chiral.TimedFilter
public import Chiral.TimedAdd
public import Chiral.SecondRemainder

/-!
# A common budget for the short evolution, the filter and its generator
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

open Real

structure Ready (A : Obs L) (n : ℕ) (g v c : ℝ) : Prop where
  short : Travels A n g v c
  low : ∀ {p : Cell L} {X : Obs L} {a : ℝ} {F : Frame (Space L)}, Diagonalizes A F →
    Envelope p n X a v → Envelope p n (channel A F g X) (c*a) v
  anti : ∀ {p : Cell L} {X : Obs L} {a : ℝ} {F : Frame (Space L)}, Diagonalizes A F →
    Envelope p n X a v → Envelope p n (generator A F g X) (c*a/g) v

def allowances (n m : ℕ) (c : ℝ) :=
  1 ≤ c ∧ cutCost n m ≤ c ∧ fee n 0 * cutCost n m ≤ c ∧
    2*π*fee n 1*cutCost n m ≤ c ∧ watchPrice n ≤ c ∧ bracketCost n ≤ c

theorem allowances_large (l m : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ n ≤ l, allowances n m N := by
  have hh (n : ℕ) : ∀ᶠ N : ℕ in Filter.atTop, allowances n m N := by
    have h (b : ℝ) : ∀ᶠ N : ℕ in Filter.atTop, b ≤ N :=
      (Filter.eventually_ge_atTop ⌈b⌉₊).mono fun N hN => (Nat.le_ceil b).trans (Nat.cast_le.mpr hN)
    filter_upwards [h 1,h (cutCost n m),h (fee n 0 * cutCost n m),h (2*π*fee n 1*cutCost n m),
      h (watchPrice n),h (bracketCost n)] with N ha hb hc hd he hf
    exact ⟨ha,hb,hc,hd,he,hf⟩
  simpa only [Finset.mem_range,Nat.lt_succ_iff] using
    (Filter.eventually_all_finset (Finset.range (l+1))).mpr (fun n _ => hh n)

theorem Travels.ready (h : Travels A n g v (cutCost n m)) (ha : A.IsHermitian)
    (hg : 0 < g) (hv : 0 ≤ v) (hh : allowances n m c) : Ready A n g v c := by
  have hc : 1 ≤ cutCost n m := le_trans (by norm_num : (1:ℝ) ≤ 2) (cutCost_two n m)
  obtain ⟨_,hb,h₁,h₂,_⟩ := hh
  constructor
  · intro p X a hx t
    exact (h hx t).mono (by positivity) (mul_le_mul_of_nonneg_right hb hx.nn) le_rfl
  · intro p X a F hf hx
    exact (h.channel ha hf hx hv hc hg).mono hv
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ hx.nn) le_rfl
  intro p X a F hf hx
  exact (h.generator ha hf hx hv hc hg).mono hv
    (div_le_div_of_nonneg_right (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ hx.nn) hg.le)
    le_rfl

theorem Timed.budget (h : Timed A l d e) (ha : A.IsHermitian)
    (hL : n+m+8 ≤ l) (hm : 8 ≤ m) (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 < g)
    (hu : 1 ≤ u) (hs : e ≤ u*g) (hc : allowances n m c) (hp : 6*u ≤ c^m)
    (hb : 3*u*c*d ≤ v) (hv : (3*u*c*d)^(m+8) ≤ v^m) :
    Ready A n g v c := by
  have hi := hc.1
  have ht : Timed A (n+m+8) d e := fun t hh => (h t hh).down hL hd
  exact Travels.ready (ht.travels hm hd he hu hs hi
    (hp.trans (pow_le_pow_right₀ hi (by omega))) hb hv) ha hg
    ((show 0 ≤ 3*u*c*d by positivity).trans hb) hc

end Scale
end Kitaev
