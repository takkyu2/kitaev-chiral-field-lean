module

public import Chiral.TimedAdd

/-!
# Initial propagation estimate directly from the finite-range spin layer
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

theorem fixed_reach (hy : star Y = -Y) (hn : 1 ≤ n) (hB : 0 < B)
    (hc : 1 ≤ c) (hh : watchPrice n ≤ c)
    (hg : Small B (n+4+6) Y b) (hv : B^2*b*|t| ≤ 1) :
    Reach (flow Y t) n (c*B) := by
  have he := Reach.motion (U := fun u : ℝ => NormedSpace.exp (u • Y)) (G := fun _ => Y)
    (t := t) (b := b) (Motion.fixed hy) hn hB hc hh (fun _ _ => hg) hv
  rwa [show flow Y t = dress (star (NormedSpace.exp (t • Y))) from funext (flow_dress hy t)]

theorem initial_timed (ha : A.IsHermitian) (hl : Layer A 1 a) (he : 2*a ≤ e)
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hh : watchPrice n ≤ c) : Timed A n c e := by
  have hs : Small 1 (n+4+6) ((-Complex.I) • A) e := by
    have h₀ := hl.nonneg
    obtain ⟨G,rfl,hG⟩ := hl
    refine ⟨fun q => (-Complex.I) • G q,Finset.smul_sum,fun q => ?_⟩
    apply Envelope.ball (fun _ ht b => ((hG q).loc _ ht b).smul_left _) (by positivity)
    · rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
      linarith [(hG q).size]
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul,Nat.cast_one,one_pow,mul_one,mul_one]
    exact (mul_le_mul_of_nonneg_left (hG q).size (by norm_num)).trans he
  intro t ht
  have hr := fixed_reach (skew_time ha) hn (by decide : 0 < 1) hc hh hs
    (t := t) (by simpa using ht)
  simpa only [evolve,Nat.cast_one,mul_one] using hr

theorem start_spin (hL : 2 ≤ L) (K : Triple) (h : Triple) (J κ : ℝ)
    (he : 2*strength K J h κ ≤ e) (hn : 1 ≤ n) (hc : 1 ≤ c) (hh : watchPrice n ≤ c) :
    Timed (spinH K J h κ L) n c e :=
  initial_timed (spinH_hermitian hL _ _ _ _) (spin_layer _ _ _ _ _) he hn hc hh

end Scale
end Kitaev
