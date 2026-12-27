module

public import Chiral.PlaneIn

/-!
# Common limits with auxiliary Clifford factors on both sides
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}

open Topology
variable {s : Sample x y} {m n : ℕ}


def Sample.sand (s : Sample x y) (v w : List Strip) (X : Obs s.t.side) :=
  mean (plus s.R) (s.mon v * s.feed X * s.mon w)

theorem Sample.eval_sand (s : Sample x y) {X : Obs s.t.side} {l : List Strip}
    (h : s.feed X = z • (s.mon l*s.base)) (v w : List Strip) :
    s.sand v w X = z * s.expect (v++l++w) := by
  rw [sand,h,Matrix.mul_smul,Matrix.smul_mul,mean_smul,expect,mon_append,mon_append,
    ← mul_assoc (s.mon v),mul_assoc _ s.base,(s.mon_comm w).eq,← mul_assoc]
  have hp := both_plus s.support
  rw [mean,mean,← mul_assoc,trace_mul_comm _ s.base,← mul_assoc,hp,mul_assoc]

theorem sand_limit (hx : Near x) (hy : Near y) (l : List Letter) (v w : List Strip) :
    PhaseLimit (plane x y) ((-1:ℂ)^l.length*tint v*tint w)
      (fun s => s.sand v w (s.t.op l)) := by
  by_cases h : code l ∈ moves
  · obtain ⟨z,c,hz,hf⟩ := to_links h
    have hg : star (-Complex.I)^c.length*tint (taps c) = (-Complex.I)^c.length := by
      rw [tint_taps,← mul_pow,star_neg,Complex.star_def,Complex.conj_I,neg_neg,mul_neg_one]
    apply ((mon_limit hx hy (v++taps c++w)).scale (z := z*(-Complex.I)^c.length) ?_).same
    · filter_upwards [inherit_size hf,Sample.feed_chain c] with s hs ht
      rw [hs]
      exact (s.eval_sand (by rw [s.feed_smul,ht,smul_smul]) v w).symm
    rw [tint_append,tint_append,star_mul',star_pow,hz]
    linear_combination (-1:ℂ)^l.length*z*tint v*tint w * hg
  apply (PhaseLimit.zero _ _).same
  filter_upwards [inherit_size (charged_word h)] with s hs
  rw [Sample.sand,s.feed_zero hs,mul_zero,zero_mul,mean,mul_zero,trace_zero]

end PlaneSpin
end Kitaev
