module

public import Chiral.EchoJump
public import Chiral.EchoJet

/-!
# Uniform short-time Pauli approximation with explicit remainder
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


def move (x y u : ℝ) : Process := fun t =>
  { toFun := evolve (staticAt x y t) u
    map_add' := fun X Y => flow_add _ _ _ _
    map_smul' := fun z X => by
      simp only [evolve,Frequency.flow,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }

theorem move_eq (x y u : ℝ) (t : View) (X : Obs t.side) :
    move x y u t X = evolve (staticAt x y t) u X := rfl

theorem static_herm (x y : ℝ) (t : View) (h : 2 ≤ t.side) :
    (staticAt x y t).IsHermitian := spinH_hermitian h _ _ _ _

theorem mild_move (x y u : ℝ) : Mild (move x y u) :=
  ⟨1,zero_le_one,fun t h X => by rw [move_eq,evolve_norm (static_herm _ _ _ h),one_mul]⟩

def totalSeries (x y u : ℝ) (A : Family) (n : ℕ) : Family :=
  ∑ k ∈ Finset.range (n+1), ((1/(k.factorial:ℝ):ℝ):ℂ) • series x y u A k

theorem echo_total (hx : Near x) (hy : Near y) (hu : 48*|u| ≤ 1) (i : Letter) (n : ℕ) :
    Echo (totalSeries x y u (word [i]) n) (totalSeries x y (-u) (mirror [i]) n) := by
  apply echo_sum
  intro k _
  simpa only [Complex.star_def,Complex.conj_ofReal] using
    (series_tree hx hy hu i k).echo.smul (((1/(k.factorial:ℝ):ℝ):ℂ))

theorem move_series (x y u : ℝ) (A : Family) (n : ℕ) (t : View) :
    run (move x y u) A t = totalSeries x y u A n t +
      tail (impulse x y u t) (series x y u A (n+1) t) n := by
  induction n with
  | zero =>
    have he : run (move x y u) A t = Frequency.flow (impulse x y u t) 1 (A t) := by
      rw [run,move_eq,evolve,Frequency.flow,Frequency.flow,impulse,one_smul,one_smul,smul_neg]
    rw [he,duhamel]
    simp [totalSeries,series,jump]
  | succ n ih =>
    rw [ih,tail_step,← add_assoc]
    have hs : totalSeries x y u A (n+1) t =
        totalSeries x y u A n t + (1/((n+1).factorial:ℝ)) • series x y u A (n+1) t := by
      rw [totalSeries,Finset.sum_range_succ,Pi.add_apply,Pi.smul_apply,Complex.coe_smul]
      rfl
    rw [hs]
    rfl

theorem move_le (x y u : ℝ) (A : Family) (n : ℕ) (t : View) (h : 2 ≤ t.side)
    (hA : ‖series x y u A (n+1) t‖ ≤ (1/2:ℝ)^(n+1)*(n+1).factorial) :
    ‖run (move x y u) A t - totalSeries x y u A n t‖ ≤ (1/2:ℝ)^(n+1) := by
  rw [move_series,add_sub_cancel_left]
  have hu : star (impulse x y u t) = -impulse x y u t := by
    rw [impulse,star_smul,star_trivial,skew_time (static_herm x y t h),smul_neg]
  exact (tail_le hu _ _).trans ((div_le_iff₀ (by positivity)).mpr hA)

theorem move_letter (hx : Near x) (hy : Near y) (hu : 48*|u| ≤ 1) (i : Letter) :
    Echo (run (move x y u) (word [i])) (run (move x y (-u)) (mirror [i])) := by
  refine ⟨(mild_move _ _ _).run (echo_word _).left,(mild_move _ _ _).run (echo_word _).right,?_⟩
  apply Seen.approx
  intro ε he
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  refine ⟨_,_,(echo_total hx hy hu i n).seen,?_⟩
  filter_upwards [eventually_large 2] with t h
  have hk := (series_tree hx hy hu i (n+1)).bound t
  exact ⟨(move_le _ _ _ _ _ _ h hk.1).trans (hn _ (Nat.le_succ _)).le,
    (move_le _ _ _ _ _ _ h hk.2).trans (hn _ (Nat.le_succ _)).le⟩

end PlaneSpin
end Kitaev
