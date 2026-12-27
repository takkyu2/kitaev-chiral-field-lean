module

public import Chiral.OrbitStep
public import Chiral.Length

/-!
# Telescoping corrections of stabilized representatives
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

open Scale

def stitchCost (a : ℝ) (n j : ℕ) := 4*a + (4*4^n*a)*(∑ i ∈ Finset.range j, ((1:ℝ)/2)^i)

theorem stitch_limit (ha : 0 ≤ a) (n j : ℕ) : stitchCost a n j ≤ (4+8*4^n)*a := by
  unfold stitchCost
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Propagation.half_sum _) (by positivity))).trans_eq
  ring

def legRadius (r j : ℕ) := 2*(r*4^j)

theorem legRadius_mono (r : ℕ) (hj : j ≤ m) : legRadius r j ≤ legRadius r m := by
  unfold legRadius
  gcongr

theorem stitch (hn : sector k ≠ 0) (hx : ‖X‖ ≤ a)
    (A : ℕ → Obs L) (ha : ∀ i ≤ j, Admissible p (legRadius r i) k (A i))
    (hb : ∀ i ≤ j, ‖A i-X‖ ≤ a*fade n i) :
    ∃ Y : Obs L, Local (p,false) (legRadius r j) Y ∧ star Y = Y ∧
      compressAt k Y = A j ∧ Envelope p n Y (stitchCost a n j) (2*r) := by
  have hv := (norm_nonneg X).trans hx
  induction j with
  | zero =>
    have hh := ha 0 le_rfl
    refine ⟨_,orbit_local hn hh.2.2,orbit_star _ _ _ hh.1,
      (orbit_value hh.2.1 _ _ _).trans (carry_self hn hh.2.2),?_⟩
    have he := hb 0 le_rfl
    simp only [fade,pow_zero,div_one,one_pow,mul_one] at he
    have ht := (orbit_norm hh.2.1 p (legRadius r 0)).trans
      ((norm_le_norm_sub_add (A 0) X).trans (add_le_add he hx))
    rw [show stitchCost a n 0 = 2*(a+a) by simp [stitchCost]; ring]
    exact Envelope.of_ball (orbit_local hn hh.2.2) (by simp [legRadius]) ht
  | succ j ih =>
    obtain ⟨Y,hl,hh,he,hy⟩ := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
    have hl' := Propagation.widen hl (legRadius_mono r (Nat.le_succ j))
    obtain ⟨W,hw,hs,hc,hv'⟩ := orbit_step hn (ha _ le_rfl) hl' hh
    refine ⟨Y+W,hl'.add hw,by rw [star_add,hh,hs],hc,?_⟩
    rw [he] at hv'
    have hm : ‖W‖ ≤ 2*a*fade n j := by
      apply hv'.trans
      apply (norm_sub_le_norm_sub_add_norm_sub _ X _).trans
      rw [norm_sub_rev X]
      exact (add_le_add ((hb _ le_rfl).trans (mul_le_mul_of_nonneg_left (fade_next _ _) hv))
        (hb _ (Nat.le_succ j))).trans_eq (by ring)
    rw [show stitchCost a n (j+1) = stitchCost a n j + 4*4^n*a*((1:ℝ)/2)^j by
      rw [stitchCost,stitchCost,Finset.sum_range_succ]; ring]
    exact hy.add (Envelope.step hw (by positivity)
      (by unfold legRadius; push_cast; exact le_of_eq (by ring)) hm)

end Soft
end Kitaev
