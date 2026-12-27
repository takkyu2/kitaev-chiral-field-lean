module

public import Chiral.RowBandwidth
public import Chiral.RowJet
public import Chiral.AbsoluteSpectrum

/-!
# A local density bound controls every commutator on the doubled space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {A B G E : Op n} {C D : n → Op d} {i : n} {a t u w : ℝ}

theorem disk_jets [Nonempty n] [Nonempty d] (c : Chart G) (h : Legs D)
    (hd : star D = D) (hg : Gᵀ = -G) (hu : 0 < u)
    (he : A * diskOp c u = A) (ha : 0 ≤ a) (hi : 2*atD (A*star A) i ≤ a^2) (t : ℝ) :
    Jets (raised D G t) (row D A i) a (16*u) := by
  intro m
  have hh := row_product_norm h ha hi (disk_power c hu m)
  rw [← mul_assoc,he] at hh
  rw [row_jet h hd hg,norm_smul,norm_pow,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq
  rw [mul_left_comm,← mul_pow]
  ring

structure SmallRows (c : Chart G) (A : Op n) (u a : ℝ) : Prop where
  band : A * diskOp c u = A
  cost : ∀ i, 2*atD (A*star A) i ≤ a^2

theorem soft_disk (c : Chart G) (hg : Gᵀ = -G) (ht : 0 < t) (hw : 2*t ≤ 8*u) :
    let A := soft (c.eval (mask t))
    A * diskOp c u = A ∧ A*star A ≤ diskOp c u := by
  dsimp only
  rw [soft_eval _ hg,diskOp,c.star_eval,c.mul_eval,c.mul_eval]
  constructor
  · apply c.eval_eq
    intro i
    unfold disk
    split
    · rw [mul_one]
    next h => rw [central_off ht (hw.trans (le_of_not_ge h)),zero_mul]
  apply c.eval_mono
  intro z
  unfold disk
  split
  · have hv := central_range ht z
    exact (mul_le_of_le_one_right hv.1 hv.2).trans hv.2
  next h => rw [central_off ht (hw.trans (le_of_not_ge h)),zero_mul]

variable {L : ℕ} [NeZero L] {k : Gauge L} {x y κ : ℝ}

def amplitude (u : ℝ) := 3000000*u

theorem soft_rows (hl : Even L) (hf : nflux k = 0) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (hu : 0 < u) (hv : u ≤ 1) (hL : 1 ≤ L*u) (ht : 0 < t) (hw : t ≤ 2*u) :
    SmallRows (chart (matrix_star k x y κ)) (soft (high k x y κ t)) u (amplitude u) := by
  let c := chart (matrix_star k x y κ)
  have he := soft_disk c (matrix_skew _ _ _ _) (show 0 < 2*t by positivity) (u := u) (by linarith)
  refine ⟨he.1,fun i => ?_⟩
  have hh := atD_mono he.2 i
  rw [diskOp,bands_eval hl hf hx hy hk c (disk u),flat_diagonal] at hh
  have hs := hh.trans (disk_density hx hy hu hv hL k κ)
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold amplitude
  nlinarith only [sq_nonneg u]

end Shell
end Kitaev
