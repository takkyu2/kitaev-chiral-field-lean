module

public import Chiral.DuoClose

/-!
# Uniform Taylor approximation for bounded skew generators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}

theorem partial_flow (ha : Matches A) (hb : Matches B)
    (ha' : ∀ n z, ‖A n z‖ ≤ a) (hb' : ∀ n z, ‖B n z‖ ≤ b) (k : ℕ) :
    ∃ X Y : Items d, Matches X ∧ Matches Y ∧
      (∀ n z, ‖Y n z‖ ≤ a*(2*b)^(k+1)) ∧
      ∀ n z, flow (B n z) 1 (A n z) = X n z + tail (B n z) (Y n z) k := by
  have he {Y : Items d} {u : ℝ} (h : ∀ n z, ‖Y n z‖ ≤ u) (n : ℕ) (z : Bool) :
      ‖bracket (Y n z) (B n z)‖ ≤ u*(2*b) := by
    have h₀ := (norm_nonneg _).trans (h n z)
    apply (bracket_le _ _).trans
    apply le_trans _ (le_of_eq (show 2 * u * b = u * (2*b) by ring))
    gcongr
    · exact h _ _
    exact hb' _ _
  induction k with
  | zero =>
    exact ⟨A,_,ha,ha.comm hb,fun n z => by simpa only [Nat.zero_add,pow_one] using he ha' n z,
      fun _ _ => duhamel _ _⟩
  | succ k ih =>
    obtain ⟨X,Y,hx,hy,hu,heq⟩ := ih
    refine ⟨_,_,hx.add (hy.rsmul (1/((k+1).factorial:ℝ))),hy.comm hb,?_,?_⟩
    · intro n z
      rw [pow_succ _ (k+1),← mul_assoc]
      exact he hu _ _
    intro n z
    rw [heq,tail_step,← add_assoc]
    rfl

theorem rotation_match (ha : Matches A) (hb : Matches B)
    (hs : ∀ n z, star (B n z) = -B n z) :
    Matches (d := d) (fun n z => flow (B n z) 1 (A n z)) := by
  obtain ⟨a,h₀,ha'⟩ := ha.bound
  obtain ⟨b,h₁,hb'⟩ := hb.bound
  apply approximate ⟨a,h₀,fun n z => by rw [flow_norm (hs n z)]; exact ha' n z⟩
  intro ε hε
  have ht : Tendsto (fun k : ℕ => a * (1/2:ℝ)^(k+1) * Real.exp (4*b)) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul a).mul_const
        (Real.exp (4*b))
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨X,Y,hx,_,hy,he⟩ := partial_flow ha hb ha' hb' k
  refine ⟨X,hx,Eventually.of_forall fun n z => ?_⟩
  rw [he,add_sub_cancel_left]
  apply (tail_le (hs n z) _ _).trans
  apply (div_le_div_of_nonneg_right (hy n z) (by positivity)).trans
  apply le_trans _ hk.le
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (4*b) (by positivity) (k+1)) (by positivity))
  rw [← mul_div_assoc, mul_assoc a,← mul_pow,show (1/2:ℝ)*(4*b) = 2*b by ring]

end SpinLimit
end Kitaev
