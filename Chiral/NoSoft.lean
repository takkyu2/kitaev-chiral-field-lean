module

public import Chiral.SoftTransfer

/-!
# Exact disappearance of the low part at a threshold below the one-particle gap
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
set_option synthInstance.maxSize 1024
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A : Op n} {t : ℝ}

theorem Chart.magnitude_eq (c : Chart A) : magnitude A = c.eval abs := by
  have he := c.eval_part
  rw [energyPart,← c.plus_eval abs (fun x => x),c.eval_id] at he
  exact add_right_cancel he

theorem Chart.diagonal_lower (c : Chart A) {f : ℝ → ℝ} (h : t • (1 : Op n) ≤ c.eval f)
    (i : n) : t ≤ f (c.v i) := by
  rw [← c.eval_const,← sub_nonneg,c.sub_eval] at h
  exact sub_nonneg.mp (undress_pos c.ok h i)

theorem Chart.central_zero (c : Chart A) (ht : 0 < t)
    (h : (2*t) • (1 : Op n) ≤ magnitude A) : c.eval (central t) = 0 := by
  rw [c.magnitude_eq] at h
  exact (c.eval_eq (g := fun _ => 0) (fun i => central_off ht (c.diagonal_lower h i))).trans c.eval_zero

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w : ℕ} {x y κ C a b : ℝ} {X Y P Z : Obs L}
variable {B F D : Op (Pin L)}


theorem no_soft (hl : Even L) (hf : nflux k = 0) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (ht : 0 < t) (he : 8*t ≤ bulkGap x y κ) :
    soft (high k x y κ t) = 0 := by
  rw [high,soft_eval _ (matrix_skew _ _ _ _)]
  exact Chart.central_zero _ (by positivity)
    ((smul_le_smul_of_nonneg_right (by linarith : 2*(2*t) ≤ bulkGap x y κ/2)
      zero_le_one).trans (matrix_lower hl hf hx hy hk))

theorem narrow_vanish (hs : soft (high k x y κ t) = 0) (p : Cell L) (l : ℕ) (Y P : Obs L) :
    narrow k x y κ t p l Y P =
      star (flow (rotor (copyC leg) (copyD leg)) (Real.pi/2)) * couple Y P := by
  simp [narrow,output,rotated,softCore,hs,blend,avg,mix,flow]

end Shell
end Kitaev
