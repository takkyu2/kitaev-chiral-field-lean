module

public import Chiral.ProbeBound
public import Chiral.SpherePower

/-!
# Polynomial tails measured from the starting radius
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

theorem probe_gen (j : Index (Site L)) (B : ℕ) (X : Obs L) :
    ‖bracket (gen j) X‖ ≤ 2*‖probe j.1.1 B X‖ := by
  have hc : Commute (eraseBall j.1.1 B X) (gen j) :=
    (project_spec _ X).1 _ (Or.inl (Finset.mem_toList.mpr (region_mem.mpr (by simp))))
  have he : bracket (gen j) (probe j.1.1 B X) = bracket (gen j) X := by
    rw [probe_eq,bracket,bracket,mul_sub,sub_mul,hc.eq]; abel
  have hh := bracket_le (gen j) (probe j.1.1 B X)
  rw [he,show ‖gen j‖ = 1 from norm_σ _ _,mul_one] at hh
  exact hh

def width (s r : ℕ) : ℝ := ((r-s:ℕ):ℝ)+1

theorem width_pos (s r : ℕ) : 0 < width s r := by unfold width; positivity

omit [NeZero L] in
theorem wide_enough (hB : 0 < B) (hs : s ≤ r) (hr : r < rad p q) (n : ℕ) :
    width s r ^ n * ((rad p q:ℝ)+1)^4 ≤ ((r:ℝ)+1)^4 * weightAt p B s (n+4) q := by
  have ha : width s r ≤ (↑(B+(rad p q-s)):ℝ) := by
    unfold width
    exact_mod_cast (show r-s+1 ≤ B+(rad p q-s) by omega)
  have hb : (rad p q:ℝ)+1 ≤ ((r:ℝ)+1)*↑(B+(rad p q-s)) := by
    have hv : 1 ≤ B+(rad p q-s) := by omega
    have hh := Nat.le_mul_of_pos_right r hv
    exact_mod_cast (show rad p q+1 ≤ (r+1)*(B+(rad p q-s)) by rw [add_mul,one_mul]; omega)
  apply (mul_le_mul (pow_le_pow_left₀ (width_pos s r).le ha n)
    (pow_le_pow_left₀ (by positivity) hb 4) (by positivity) (by positivity)).trans_eq
  rw [weightAt,mul_pow,pow_add]; ring

theorem Watches.tail (h : Watches p B s (n+4) X a) (hB : 0 < B) (hr : s ≤ r) :
    ‖loss (p,false) r X‖ * width s r ^ n ≤ 2*a*((r:ℝ)+1)^4 * powerBill := by
  have ha := h.nn
  have hw := width_pos s r
  apply (mul_le_mul_of_nonneg_right (loss_bracket _ _ _) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (sphere_power p (region p r)ᶜ) (by positivity))
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mem_compl,region_mem] at hj
  have hi := wide_enough hB hr (lt_of_not_ge hj) n
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_assoc]
  apply (mul_le_mul (probe_gen j B X) hi (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (h j.1.1)
    (show 0 ≤ ((r:ℝ)+1)^4 by positivity)]

end Scale
end Kitaev
