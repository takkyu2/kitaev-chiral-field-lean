module

public import Chiral.PlaneChain

/-!
# Common physical vacuum limit of every finite Pauli product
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


theorem Sample.chain_eq (s : Sample x y) (l : List Link) :
    (-Complex.I)^l.length • (s.mon (taps l) * plus s.R) = plus (s.t.chain l * s.R) := by
  induction l with
  | nil => simp [mon,taps,View.chain]
  | cons e l ih =>
    have hs : sector s.k * (s.t.chain l*s.R) = s.t.chain l*s.R := by
      rw [← mul_assoc,← (s.chain_sector _).eq,mul_assoc,s.support]
    rw [taps_cons,mon_append,mul_assoc,List.length_cons,pow_succ',mul_smul,
      ← Matrix.mul_smul,ih,mon_edge s e hs]
    simp [View.chain,mul_assoc]

theorem Sample.chain_read (s : Sample x y) (l : List Link) :
    mean s.R (s.t.chain l) = (-Complex.I)^l.length * s.expect (taps l) := by
  have hu := congrArg trace (s.chain_eq l)
  have hv (X : Obs s.t.side) : trace (plus X) = trace X := by simp [plus,trace,Fintype.sum_sum_type]
  rw [trace_smul,hv,trace_mul_comm,trace_mul_comm (s.t.chain l)] at hu
  exact hu.symm

theorem chain_limit (hx : Near x) (hy : Near y) (l : List Link) :
    PhaseLimit (plane x y) 1 (fun s => mean s.R (s.t.chain l)) := by
  simp_rw [Sample.chain_read]
  apply (mon_limit hx hy _).scale
  rw [tint_taps,star_pow,star_neg,Complex.star_def,Complex.conj_I,neg_neg,one_mul,← mul_pow]
  simp

theorem local_limit (hx : Near x) (hy : Near y) (l : List Letter) :
    PhaseLimit (plane x y) ((-1:ℂ)^l.length) (fun s => mean s.R (s.t.op l)) := by
  by_cases hh : code l ∈ moves
  · obtain ⟨z,v,hz,hv⟩ := to_links hh
    apply ((chain_limit hx hy v).scale (z := z) (by rw [mul_one]; exact hz)).same
    filter_upwards [inherit_size hv] with s hs
    rw [hs,mean_smul]
  apply (PhaseLimit.zero _ _).same
  filter_upwards [inherit_size (charged_word hh)] with s hs
  have hs' : flat s.t.side * s.R = s.R := by
    rw [← s.support,← mul_assoc,flat_sector s.big s.flat]
  rw [← s.state.compress (flat_proj _).isSelfAdjoint hs',hs]
  simp [mean]

end PlaneSpin
end Kitaev
