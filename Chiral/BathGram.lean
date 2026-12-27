module

public import Chiral.BathNormalize
public import Chiral.BathData

/-!
# Exact orthogonalization on every sufficiently large torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

variable {s : Profile} {n : ℕ} {p q : Family}

theorem orthogonalize (hn : n ≤ 15) (hp : Almost L s n p) :
    ∃ q, Ortho L s n q ∧ close L s n p q := by
  induction n with
  | zero => exact ⟨p,by simp [Ortho],by simp [close]⟩
  | succ n ih =>
    obtain ⟨q,hq,hc⟩ := ih (by omega) (fun i hi j hj => hp i (by omega) j (by omega))
    obtain ⟨y,hy,he,hd⟩ := next_vector (by omega : n < 15) hp hq hc
    refine ⟨fun i => if i = n then y else q i,?_,?_⟩
    · intro i hi j hj
      dsimp only
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
      · simpa only [ite_eq_right hi.ne,ite_eq_right hj.ne] using hq i hi j hj
      · rw [ite_eq_right hi.ne,ite_eq_left rfl,prod_symm,he i hi,ite_eq_right hi.ne]
      · rw [ite_eq_left rfl,ite_eq_right hj.ne,ite_eq_right hj.ne',he j hj]
      · simpa using hy
    intro i hi
    dsimp only
    split
    next heq => subst i; exact hd
    next hne => exact hc i (by omega)

theorem actual_basis (hL : 10^430 ≤ L) {s : Profile} {c : Chain}
    (hg : c.checkGram s = true) :
    ∃ q, Ortho L s 15 q ∧
      ∀ i < 15, size L s (q i - c.basis i) ≤ 2 / 10^11 := by
  obtain ⟨q,hq,hc⟩ := orthogonalize (by decide : 15 ≤ 15)
    (p := c.basis) (L := L) (s := s)
    (fun _ hi _ hj => Chain.gram_bound hL hg hi hj)
  exact ⟨q,hq,fun i hi => (hc i hi).trans (rad_hi hi)⟩

theorem size_triangle (L : ℕ) [NeZero L] (s : Profile) (a b c : ℝ → ℝ) :
    size L s (a - c) ≤ size L s (a - b) + size L s (b - c) := by
  simpa only [sub_add_sub_cancel] using size_add L s (a-b) (b-c)

theorem size_add_sub (L : ℕ) [NeZero L] (s : Profile) (p q x y : ℝ → ℝ) :
    size L s ((p+q)-(x+y)) ≤ size L s (p-x) + size L s (q-y) := by
  rw [show p+q-(x+y) = p-x+(q-y) by abel]
  exact size_add _ _ _ _

theorem size_scale_sub {a M e : ℝ} {p q : ℝ → ℝ} (ha : |a| ≤ M)
    (he : size L s (p-q) ≤ e) : size L s (a • p - a • q) ≤ M*e := by
  rw [← smul_sub,size_scale]
  exact mul_le_mul ha he (size_nn _ _ _) ((abs_nonneg _).trans ha)

structure Jacobi (L : ℕ) [NeZero L] (s : Profile) (c : Chain) (q : Family) : Prop where
  ortho : Ortho L s 15 q
  first : size L s (1 - scalar c.first • q 0) ≤ 1 / 10^10
  action : ∀ i < 14, size L s (raise (q i) - c.applyRow q i) ≤ 1 / 10^9

theorem jacobi (hL : 10^430 ≤ L) {s : Profile} {c : Chain}
    (hg : c.checkGram s = true) (h : c.checkChain = true) : ∃ q, Jacobi L s c q := by
  obtain ⟨q,hq,hc⟩ := actual_basis hL hg
  refine ⟨q,hq,?_,?_⟩
  · rw [size_swap]
    refine (size_triangle L s _ (scalar c.first • c.basis 0) _).trans ?_
    rw [size_swap L s _ 1]
    exact (add_le_add (size_scale_sub (Chain.first_bound h) (hc 0 (by decide)))
      (Chain.tip_bound L s h)).trans (by norm_num)
  intro i hi
  have hb := Chain.read_line h hi
  have hs : size L s (raise (q i) - raise (c.basis i)) ≤ 6*(2 / 10^11) := by
    rw [show raise (q i) - raise (c.basis i) = raise (q i - c.basis i)
      by funext t; simp only [raise,Pi.sub_apply,mul_sub]]
    exact (raise_bound L s _).trans (mul_le_mul_of_nonneg_left (hc i (by omega)) (by norm_num))
  have ht : size L s (c.applyRow q i - c.applyRow c.basis i) ≤ 3*(6*(2 / 10^11)) := by
    apply (size_add_sub L s _ _ _ _).trans
    exact (add_le_add ((size_add_sub L s _ _ _ _).trans (add_le_add
      (size_scale_sub hb.1 (hc i (by omega))) (size_scale_sub hb.2.1 (hc (i+1) (by omega)))))
      (size_scale_sub hb.2.2.1 (hc (i-1) (by omega)))).trans (by norm_num)
  rw [size_swap] at ht
  exact (size_triangle L s _ (raise (c.basis i)) _).trans
    ((add_le_add hs ((size_triangle L s _ (c.applyRow c.basis i) _).trans
      (add_le_add (Chain.line_bound L s h hi) ht))).trans (by norm_num))

abbrev Basis (L : ℕ) [NeZero L] (s : Bool) (q : Family) :=
  Jacobi L (.signed s) (chain s) q

theorem exists_basis (hL : 10^430 ≤ L) (s : Bool) : ∃ q, Basis L s q :=
  jacobi hL (gram_checked s) (chain_checked s)

end Bath

end Defect
end Kitaev
