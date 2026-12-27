module

public import Chiral.EchoTaylor
public import Chiral.TimedWalk

/-!
# Passing to any fixed time by composing uniform short steps
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


theorem static_all (x y : ℝ) (L : ℕ) [NeZero L] :
    (exactH L x y 0).IsHermitian := by
  rw [exactH,spinH,Complex.ofReal_zero,zero_smul,sub_zero]
  exact H_hermitian _ _ _ _

theorem move_one (x y u : ℝ) : run (move x y u) 1 = 1 := by
  funext t
  have hh := skew_time (static_all x y t.side)
  rw [run,move_eq,evolve,staticAt,flow_dress hh,Pi.one_apply,dress_one (star_unit (exp_unit hh _))]

theorem move_mul (x y u : ℝ) (A B : Family) :
    run (move x y u) (A*B) = run (move x y u) A * run (move x y u) B := by
  funext t
  have hh := skew_time (static_all x y t.side)
  simp only [run,move_eq,evolve,staticAt,flow_dress hh,Pi.mul_apply,
    dress_mul (star_unit (exp_unit hh _))]

theorem move_word (hx : Near x) (hy : Near y) (hu : 48*|u| ≤ 1) (l : List Letter) :
    Echo (run (move x y u) (word l)) (run (move x y (-u)) (mirror l)) := by
  induction l with
  | nil =>
    have h := echo_word []
    simp only [mirror,List.length_nil,pow_zero,one_smul,show word [] = 1 from rfl,move_one] at h ⊢
    exact h
  | cons i l ih =>
    rw [show i::l = [i]++l from rfl,word_append,mirror_append,move_mul,move_mul]
    exact (move_letter hx hy hu i).mul ih

theorem Echo.brief (h : Echo A B) (hx : Near x) (hy : Near y) (hu : 48*|u| ≤ 1) :
    Echo (run (move x y u) A) (run (move x y (-u)) B) :=
  h.process (mild_move _ _ _) (mild_move _ _ _) fun l => (move_word hx hy hu l).seen

theorem run_add_time (x y u v : ℝ) (A : Family) :
    run (move x y (u+v)) A = run (move x y u) (run (move x y v) A) := by
  funext t
  simp only [run,move_eq,Scale.evolve_times,Function.comp_apply]

theorem Echo.times (h : Echo A B) (hx : Near x) (hy : Near y) (hu : 48*|u| ≤ 1) (n : ℕ) :
    Echo (run (move x y (n*u)) A) (run (move x y (-(n*u))) B) := by
  induction n with
  | zero =>
    have hv (X : Family) : run (move x y 0) X = X := by
      funext t
      rw [run,move_eq,evolve,Frequency.flow_zero]
    simpa only [Nat.cast_zero,zero_mul,neg_zero,hv] using h
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*u),neg_add,run_add_time,run_add_time]
    exact ih.brief hx hy hu

theorem Echo.move_time (h : Echo A B) (hx : Near x) (hy : Near y) (u : ℝ) :
    Echo (run (move x y u) A) (run (move x y (-u)) B) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (48*|u|)
  have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hu : 48*|u/(n:ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp,one_mul]; exact hn.le
  simpa only [mul_div_cancel₀ _ hp.ne'] using h.times hx hy hu n

end PlaneSpin
end Kitaev
