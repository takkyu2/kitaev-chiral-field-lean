module

public import Chiral.PlanePowerLimit
public import Chiral.PlaneRealPoly

/-!
# Fixed polynomials in the one-particle Hamiltonian at varying mass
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


theorem entry_diff (s : Sample x y) (A B : Op (Pin s.t.side)) (i j : Strip) :
    ‖entry s.t s.k A i j - entry s.t s.k B i j‖ ≤ ‖A-B‖ := by
  rw [entry,entry,← sub_mul,← mul_sub,norm_mul,norm_mul,s.norm_align,s.norm_align,
    one_mul,mul_one,← Matrix.sub_apply]
  exact SignApprox.entry_le _ _ _

theorem varied_limit (hx : Near x) (hy : Near y) (i j : Strip) (n : ℕ) :
    PhaseLimit (plane x y) (parity i j) fun s =>
      entry s.t s.k (matrix s.k x y s.m^n) i j := by
  apply PhaseLimit.approx
  intro ε hε
  refine ⟨_,power_limit i j n,?_⟩
  have hm := (mass_goes (x := x) (y := y)).abs.mul_const (powerFee n)
  rw [abs_zero,zero_mul] at hm
  filter_upwards [hm.eventually (gt_mem_nhds hε)] with s hs
  exact (entry_diff _ _ _ _ _).trans ((power_shift s.k hx hy s.small n).trans hs.le)

theorem double_limit (hx : Near x) (hy : Near y) (i j : Strip) {a : ℕ → ℂ}
    (ha : ∀ k, star (a k) = a k) (m : ℕ) :
    PhaseLimit (plane x y) (parity i j) fun s =>
      let A := polyOp a m (matrix s.k x y s.m)
      entry s.t s.k (A*A) i j := by
  have hh (s : Sample x y) :
      let A := polyOp a m (matrix s.k x y s.m)
      entry s.t s.k (A*A) i j = ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        (a k*a l) * entry s.t s.k (matrix s.k x y s.m^(k+l)) i j := by
    simp only [entry,polyOp,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pow_add]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    rw [← pow_add,← pow_add,add_comm l k]
    ring
  apply PhaseLimit.same _ (Eventually.of_forall (fun s => (hh s).symm))
  apply PhaseLimit.sum
  intro k hk
  apply PhaseLimit.sum
  intro l hl
  exact (varied_limit hx hy i j _).scale (by rw [star_mul',ha,ha,mul_comm])

end PlaneSpin
end Kitaev
