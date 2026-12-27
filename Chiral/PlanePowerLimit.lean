module

public import Chiral.PlaneEntry
public import Chiral.PhaseLimit
public import Chiral.PlaneEmbed

/-!
# A common oriented limit for each fixed power of the zero-mass Hamiltonian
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


def parity (i j : Strip) := colorSign i.2 * colorSign j.2

theorem unit_entry (i j : Strip) : PhaseLimit (plane x y) (parity i j) fun s =>
    entry s.t s.k 1 i j := by
  by_cases hh : i = j
  · subst j
    apply (PhaseLimit.constant (z := 1) (by cases h : i.2 <;> simp [parity,h,colorSign])).same
    filter_upwards with s
    rw [entry,Matrix.one_apply_eq,mul_one,s.t.align_sq s.even s.flat]
  apply (PhaseLimit.zero _ _).same
  filter_upwards [inherit_size (site_exact i j)] with s hs
  rw [entry,Matrix.one_apply,ite_eq_right (show s.t.pin i ≠ s.t.pin j from
    (Wick.point_inj _).ne (mt hs hh)),mul_zero,zero_mul]

theorem power_row (s : Sample x y) (i j : Strip) (n : ℕ) :
    entry s.t s.k (matrix s.k x y 0^(n+1)) i j =
      Complex.I*colorSign i.2*entry s.t s.k (matrix s.k x y 0^n) (along i 2) j +
      (x:ℂ)*(Complex.I*colorSign i.2*entry s.t s.k (matrix s.k x y 0^n) (along i 0) j) +
      (y:ℂ)*(Complex.I*colorSign i.2*entry s.t s.k (matrix s.k x y 0^n) (along i 1) j) := by
  have he : matrix s.k x y 0 = hop s.k 2 + x • hop s.k 0 + y • hop s.k 1 := by
    rw [matrix,Matter.generator,zero_smul,add_zero]; rfl
  rw [pow_succ',← hop_row s.even s.flat,← hop_row s.even s.flat,← hop_row s.even s.flat]
  rw [he,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul]
  simp only [entry,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
  ring

theorem power_limit (i j : Strip) (n : ℕ) :
    PhaseLimit (plane x y) (parity i j) fun s => entry s.t s.k (matrix s.k x y 0^n) i j := by
  induction n generalizing i with
  | zero => simpa using unit_entry (x := x) (y := y) i j
  | succ n ih =>
    have h (a : Axis) := (ih (along i a)).scale (z := Complex.I*colorSign i.2) (w := parity i j)
      (by cases hi : i.2 <;> cases hj : j.2 <;> simp [parity,along,colorSign,hi,hj])
    simp_rw [power_row]
    exact ((h 2).add ((h 0).scale (by rw [Complex.star_def,Complex.conj_ofReal,mul_comm]))).add
      ((h 1).scale (by rw [Complex.star_def,Complex.conj_ofReal,mul_comm]))

end PlaneSpin
end Kitaev
