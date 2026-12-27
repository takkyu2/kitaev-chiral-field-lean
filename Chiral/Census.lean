module

public import Chiral.Gauge

/-!
# Counting neighbourhoods of negative faces and summing dyadic errors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


def count (u v : Cell L → Bool) (m : ℕ) (r : Cell L) : ℝ :=
  ∑ i ∈ Finset.range (2*m), ∑ j ∈ Finset.range (2*m),
    bad u v (place (base r m) i j)

variable {u v : Cell L → Bool} {m : ℕ} {r : Cell L}

omit [NeZero L] in
theorem bad_nonneg (u v : Cell L → Bool) (r : Cell L) : 0 ≤ bad u v r := by
  unfold bad
  split <;> norm_num

omit [NeZero L] in
theorem count_nonneg (u v : Cell L → Bool) (m : ℕ) (r : Cell L) : 0 ≤ count u v m r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bad_nonneg _ _ _

omit [NeZero L] in
theorem dirty_count (h : ¬ Clean u v r m) : 1 ≤ count u v m r := by
  unfold Clean at h
  push Not at h
  obtain ⟨i,j,hi,hj,he⟩ := h
  have hb : 1 ≤ bad u v (place (base r m) i j) := by
    unfold bad at *
    split at he
    · exact (he rfl).elim
    next hh => rw [ite_eq_right hh]
  refine le_trans (le_trans hb (Finset.single_le_sum
    (f := fun j => bad u v (place (base r m) i j))
    (fun _ _ => bad_nonneg _ _ _) (Finset.mem_range.mpr hj))) ?_
  exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => bad_nonneg _ _ _)
    (Finset.mem_range.mpr hi)

theorem bad_sum (u v : Cell L → Bool) :
    ∑ r, bad u v r = (negativeFaces u v : ℝ) := by
  unfold bad negativeFaces ex ey
  push_cast
  rfl

theorem count_total (u v : Cell L → Bool) (m : ℕ) :
    ∑ c : Point L, count u v m (cell c) =
      2 * (2*(m:ℝ))^2 * negativeFaces u v := by
  have he (i j : ℕ) :
      ∑ r : Cell L, bad u v (place (base r m) i j) = (negativeFaces u v : ℝ) := by
    rw [← bad_sum]
    apply Fintype.sum_equiv ((Equiv.subRight ((m : ZMod L),(m : ZMod L))).trans
      (Equiv.addRight ((i : ZMod L),(j : ZMod L))))
    intro r; rfl
  have h : ∑ r, count u v m r = (2*(m:ℝ))^2 * negativeFaces u v := by
    unfold count
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Cell L))) (t := Finset.range (2*m)),he]
    simp
    ring
  rw [Fintype.sum_sum_type]
  change (∑ r, count u v m r) + (∑ r, count u v m r) = _
  rw [h]
  ring

variable {p K : ℕ} {A E : ℝ} {g : Point L → ℝ}

omit [NeZero L] in
theorem cutoff_step (hE : 0 ≤ E) (hA : 0 ≤ A) (h : ∀ c : Point L, g c ≤ E)
    (he : ∀ c : Point L, Clean u v (cell c) m → g c ≤ A) (c : Point L) :
    g c ≤ min (g c) A + E * count u v m (cell c) := by
  by_cases hc : Clean u v (cell c) m
  · rw [min_eq_left (he c hc)]
    exact le_add_of_nonneg_right (mul_nonneg hE (count_nonneg _ _ _ _))
  have hh := le_mul_of_one_le_right hE (dirty_count hc)
  rcases le_total (g c) A with hl|hl
  · rw [min_eq_left hl]
    exact le_add_of_nonneg_right (hE.trans hh)
  rw [min_eq_right hl]
  exact (h c).trans (hh.trans (le_add_of_nonneg_left hA))

theorem cutoff_sum (hE : 0 ≤ E) (hA : 0 ≤ A) (h : ∀ c : Point L, g c ≤ E)
    (he : ∀ c : Point L, Clean u v (cell c) m → g c ≤ A) :
    ∑ c, g c ≤ (∑ c, min (g c) A) + E * (2 * (2*(m:ℝ))^2 * negativeFaces u v) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ => cutoff_step hE hA h he c)
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,count_total] at hs

def decay (A : ℝ) (k : ℕ) := A / ((2:ℝ)^k)^3

def tailCost (A : ℝ) (k : ℕ) := 16384 * A / (2:ℝ)^k

theorem tail_step (A : ℝ) (k : ℕ) :
    tailCost A k = tailCost A (k+1) +
      decay A k * (2 * (2*(radius (k+1):ℝ))^2) := by
  unfold tailCost decay radius
  push_cast
  rw [pow_add (2:ℝ) (k+1) 4,pow_succ (2:ℝ) k]
  field_simp
  ring

theorem decay_nn (hA : 0 ≤ A) (k : ℕ) : 0 ≤ decay A k := by unfold decay; positivity

theorem sum_tail (hA : 0 ≤ A) (hp : p ≤ K)
    (h : ∀ k ≤ K, ∀ c : Point L, Clean u v (cell c) (radius k) → g c ≤ decay A k) :
    ∑ c, min (g c) (decay A p) ≤
      2*(L:ℝ)^2*decay A K + tailCost A p * negativeFaces u v := by
  induction hp using Nat.decreasingInduction with
  | self =>
    have hs : ∑ c, min (g c) (decay A K) ≤ ∑ _ : Point L, decay A K :=
      Finset.sum_le_sum fun _ _ => min_le_right _ _
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    refine le_trans hs (le_trans (le_of_eq ?_) (le_add_of_nonneg_right ?_))
    · simp only [Point,Cell,Fintype.card_sum,Fintype.card_prod,ZMod.card,Nat.cast_add,Nat.cast_mul]
      ring
    unfold tailCost
    positivity
  | of_succ k hk ih =>
    have hh := cutoff_sum (decay_nn hA k) (decay_nn hA (k+1))
      (g := fun c => min (g c) (decay A k)) (fun _ => min_le_right _ _)
      (u := u) (v := v) (m := radius (k+1))
      (fun c hc => (min_le_left _ _).trans (h _ hk c hc))
    have hs : ∑ c, min (min (g c) (decay A k)) (decay A (k+1)) ≤
        ∑ c, min (g c) (decay A (k+1)) :=
      Finset.sum_le_sum fun _ _ => min_le_min (min_le_left _ _) le_rfl
    rw [tail_step A k]
    exact le_trans hh (le_trans (add_le_add_left (hs.trans ih) _) (le_of_eq (by ring)))

theorem sum_bound (hE : 0 ≤ E) (hA : 0 ≤ A) (hp : p ≤ K)
    (hg : ∀ c : Point L, g c ≤ E)
    (h : ∀ k ≤ K, ∀ c : Point L, Clean u v (cell c) (radius k) → g c ≤ decay A k) :
    ∑ c, g c ≤ 2*(L:ℝ)^2*decay A K +
      (tailCost A p + E * (2*(2*(radius p:ℝ))^2)) * negativeFaces u v := by
  refine le_trans (cutoff_sum hE (decay_nn hA p) hg (h _ hp)) ?_
  exact le_trans (add_le_add_left (sum_tail hA hp h) _) (le_of_eq (by ring))

end Patch
end Kitaev
