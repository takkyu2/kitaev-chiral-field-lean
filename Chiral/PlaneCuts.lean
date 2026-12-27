module

public import Chiral.PlaneDoubleLimit

/-!
# The local limit of the contracting coefficients on a smoothed positive-energy band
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


theorem square_perturb {n : Type} [Fintype n] [DecidableEq n] {A B : Op n}
    (ha : ‖A‖ ≤ 1) (he : ‖A-B‖ ≤ ε) (hu : ε ≤ 1) : ‖A*A-B*B‖ ≤ 3*ε := by
  have hb : ‖B‖ ≤ 2 := by
    have h := norm_sub_norm_le B A
    rw [norm_sub_rev] at h
    linarith
  have hp := (norm_mul_le (A-B) A).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ha).trans he)
  have hq := (norm_mul_le B (A-B)).trans
    (mul_le_mul hb he (norm_nonneg _) (by norm_num))
  rw [show A*A-B*B = (A-B)*A+B*(A-B) by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hp hq).trans_eq (by ring))

theorem cut_limit (hx : Near x) (hy : Near y) (hu : 0 < u) (i j : Strip) :
    PhaseLimit (plane x y) (parity i j) fun s => entry s.t s.k (s.half u) i j := by
  apply PhaseLimit.approx
  intro ε he
  obtain ⟨m,a,ha,hb⟩ := real_mask hu (show 0 < min 1 (ε/3) by positivity)
  refine ⟨_,double_limit hx hy i j ha m,Eventually.of_forall fun s => ?_⟩
  have hp := (chart (matrix_star s.k x y s.m)).poly_error (matrix_bounded hx hy s.small _)
    (show 0 ≤ min 1 (ε/3) by positivity) hb
  exact (entry_diff s _ _ i j).trans ((square_perturb (high_unit _ _ _ _ _) hp (min_le_left _ _)).trans
    (by linarith only [min_le_right (1:ℝ) (ε/3)]))

theorem Sample.cross_comb (s : Sample x y) (i j : Strip) (u : ℝ) :
    s.comb u i*s.t.gammaAt s.k j+s.t.gammaAt s.k j*s.comb u i =
      entry s.t s.k (s.half u) i j • (2 : Op (Space s.t.side ⊕ Space s.t.side)) := by
  rw [Sample.comb,View.gammaAt,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,← smul_add,
    ← smul_add,row_anticomm (gamma_graded (legs s.t.side)),smul_smul,smul_smul,entry]
  congr 1; ring

end PlaneSpin
end Kitaev
