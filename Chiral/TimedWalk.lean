module

public import Chiral.ConeWalk

/-!
# All-time extension with polynomial growth at a smaller frequency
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

theorem evolve_times (A : Obs L) (u t : ℝ) :
    evolve A (u+t) = evolve A u ∘ evolve A t := by
  funext X
  let Z := (-Complex.I) • A
  have ht (Y : Obs L) (x y : ℝ) : NormedSpace.exp ((x+y) • Y) =
      NormedSpace.exp (x • Y) * NormedSpace.exp (y • Y) := by
    rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left _).smul_right _)]
  change NormedSpace.exp ((u+t) • (-Z)) * X * NormedSpace.exp ((u+t) • Z) =
    flow Z u (flow Z t X)
  rw [ht (-Z),add_comm u t,ht Z]
  simp only [flow,mul_assoc]

theorem Reach.repeat_time (h : Reach (evolve A t) n d) (hd : 0 ≤ d) (m : ℕ) :
    Walk (evolve A (m*t)) n m d := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_mul,show evolve A 0 = id by funext X; exact flow_zero _ _]
    exact Walk.start _ _ _
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,evolve_times]
    exact ih.succ hd h

theorem Timed.repeat_time (h : Timed A n d e) (hd : 0 ≤ d) (hm : 0 < m)
    (ht : e*|t| ≤ m) (hv : 2*(m:ℝ) ≤ c^n) :
    Reach (evolve A t) n (m*c*d) := by
  have hp : (0:ℝ) < m := by positivity
  have hh : e*|t/(m:ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp,one_mul]; exact ht
  have hw := ((h _ hh).repeat_time hd m).finish hm hd hv
  rw [mul_div_cancel₀ _ hp.ne'] at hw
  exact hw

def elapsed (g t : ℝ) := max 1 (g*|t|)

theorem elapsed_one (g t : ℝ) : 1 ≤ elapsed g t := le_max_left _ _

theorem Timed.long (h : Timed A n d e) (hn : 1 ≤ n) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hv : 1 ≤ v) (hs : e ≤ v*g) (hc : 1 ≤ c) (hp : 6*v ≤ c^n) (t : ℝ) :
    Reach (evolve A t) n (3*v*c*d * elapsed g t ^ 2) := by
  let m := ⌈e*|t|⌉₊+1
  have hm : 0 < m := Nat.succ_pos _
  have ht : e*|t| ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hu := elapsed_one g t
  have hh : 1 ≤ v*elapsed g t := one_le_mul_of_one_le_of_one_le hv hu
  have h₀ : 0 ≤ v := zero_le_one.trans hv
  have hg' : e*|t| ≤ v*elapsed g t := by
    apply (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) h₀
  have hb : (m:ℝ) ≤ 3*v*elapsed g t := by
    dsimp [m]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ e*|t| by positivity),hh,hg']
  have hm' : 2*(m:ℝ) ≤ (c*elapsed g t)^n := by
    rw [mul_pow]
    apply le_trans _ (mul_le_mul hp (le_self_pow₀ hu (by omega : n ≠ 0))
      (by linarith) (by positivity))
    linarith only [hb]
  apply (h.repeat_time hd hm ht hm').mono (by have := zero_le_one.trans hu; positivity)
  have := zero_le_one.trans hu
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ c*elapsed g t)) hd).trans_eq
  ring

end Scale
end Kitaev
