module

public import Chiral.OuterCost

/-!
# Rotation in a truncated spatial region compared to the full evolution
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Pauli Frequency Scale Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {s k r n : ℕ}
variable {X Y V G : Obs L} {a b c t u v ε : ℝ} {W : Cell L → Obs L}

open NormedSpace

theorem rotate_cost (hg : star G = -G) (hv : star V = -V) (X : Obs L)
    (h : ∀ u : ℝ, u ∈ Set.Icc 0 1 → ‖bracket (G-V) (flow G u X)‖ ≤ b) :
    ‖flow G 1 X - flow V 1 X‖ ≤ b := by
  let f (u : ℝ) := dress (exp (u • V)) (dress (star (exp (u • G))) X)
  let f' (u : ℝ) := dress (exp (u • V))
    (-bracket (G-V) (dress (star (exp (u • G))) X))
  have hd (u : ℝ) : HasDerivAt f (f' u) u := by
    have he := (Motion.fixed hv).outward ((Motion.fixed hg).inward X u)
    have ha (Y : Obs L) : -bracket (G-V) Y = bracket Y G - bracket Y V := by
      unfold bracket
      noncomm_ring
    unfold f f'
    rw [ha]
    exact he
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := b) (fun u _ => (hd u).hasDerivWithinAt)
    (fun u hu => by
      rw [show f' u = _ from rfl,norm_dress (exp_unit hv _),norm_neg,← flow_dress hg]
      exact h u hu) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hi : f 0 = X := by simp [f,dress]
  rw [hi,sub_zero,norm_one,mul_one] at he
  rw [flow_dress hg,flow_dress hv,← norm_dress (exp_unit hv 1),dress_sub,
    dress_cancel (exp_unit hv 1)]
  exact he

theorem split_cost (hw : ∀ q, Envelope q 11 (W q) b 1)
    (hs : ∀ q, star (W q) = -W q) (hx : Watches p 1 0 5 X a)
    (hc : a * Real.exp (rowPrice 5*b) ≤ c)
    {T : Finset (Cell L)} (ht : ∀ q ∉ T, r ≤ rad p q) :
    ‖flow (∑ q, W q) 1 X - flow (∑ q ∈ T, W q) 1 X‖ ≤ outerBill c b / ((r:ℝ)+1) := by
  have hg (S : Finset (Cell L)) : star (∑ q ∈ S, W q) = -∑ q ∈ S, W q := by
    simp only [star_sum,hs,Finset.sum_neg_distrib]
  apply rotate_cost (hg _) (hg _)
  intro u hu
  have ha := hx.nn
  have hb := (hw p).nn
  have hp := rowPrice_nn 5
  have hh : Scale.Small 1 (5+6) (∑ q, W q) b :=
    ⟨W,rfl,fun q => by simpa using hw q⟩
  have hy : Watches p 1 0 5 (flow (∑ q, W q) u X) c := by
    intro q
    apply (hx.fixed one_pos (hg _) hh u q).trans
    rw [Nat.cast_one,one_pow,mul_one,abs_of_nonneg hu.1]
    apply le_trans _ hc
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (mul_nonneg hp hb) hu.2)) ha
  rw [show (∑ q, W q) - (∑ q ∈ T, W q) = ∑ q ∈ Tᶜ, W q by
    rw [sub_eq_iff_eq_add,add_comm,Finset.sum_add_sum_compl],le_div_iff₀ (by positivity),mul_comm]
  exact far_cost hy hw (fun q hq => ht q (Finset.mem_compl.mp hq))

end SpinLimit
end Kitaev
