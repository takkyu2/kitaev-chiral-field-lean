module

public import Chiral.DistantRow
public import Chiral.FlipBlock

/-!
# Construction of an almost invisible parity reversal of low excitation energy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

set_option synthInstance.maxSize 1024

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w : ℕ} {x y κ t C a b : ℝ} {X Y P Z : Obs L}
variable {B F D : Op (Pin L)}

variable {u : ℝ}

structure Reversal (H J W : Op (Duplex (Space L))) (w a : ℝ) : Prop where
  refl : Reflection J
  parity : J * topBlock (Space L) = (1-topBlock (Space L))*J
  jets : Jets H J 2 w
  near : ‖J*W-W*J‖ ≤ a

def interference (L s : ℕ) := 4*area s/(L:ℝ)

theorem soft_flip (hL : 2 ≤ L) (hl : Even L) (hf : nflux k = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hu : 0 < u)
    (hn : soft (high k x y κ u) ≠ 0)
    (hs : s < L/2) (ho : Local (p,false) s X) (l : ℕ) :
    ∃ J, Reversal (copyEnergy k x y κ) J (observe k p (X*X))
      (bandwidth l u) (interference L s * ‖X‖^2) := by
  let c := chart (matrix_star k x y κ)
  have he : diskOp c u ≠ 0 := by
    intro hh
    have hv := (soft_disk c (matrix_skew _ _ _ _) (show 0 < 2*u by positivity)
      (u := u) (by linarith)).1
    rw [hh,mul_zero] at hv
    exact hn hv.symm
  obtain ⟨A,i,hA,hi⟩ := flat_row hl hf hx hy hk c he (pins p s)
  have h := copies (legs L)
  have hc : star (copyC (leg (L := L))) = copyC leg := funext fun j => (h.left j).herm.star_eq
  have hd := pair_legs h
  refine ⟨row (copyC leg) A i,hA.reflection hd hc i,odd_row _ _ _,?_,?_⟩
  · have hj := disk_jets c hd hc (matrix_skew _ _ _ _) hu hA.band
      (by norm_num : (0:ℝ) ≤ 2) (i := i) (by rw [hA.unit]; norm_num) (loopEnergy k x y κ)
    exact hj.mono (by norm_num) (by positivity) le_rfl (bandwidth_ge _ hu.le)
  have hw := observe_piece hL hs (ho.mul ho) k
  have hb := row_overlap (fun j => (h.left j).unit) (fun j hj => cross_zero.mp (hw.1 j hj)) hi
  apply hb.trans
  have hv : ‖observe k p (X*X)‖ ≤ ‖X‖^2 := by
    rw [sq]; exact (observe_bound _ _ _).trans (norm_mul_le _ _)
  apply (mul_le_mul (div_le_div_of_nonneg_right (card_pins p s) (Nat.cast_nonneg L))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)) (by positivity)
    (by unfold area; positivity)).trans_eq
  unfold interference
  ring

end Shell
end Kitaev
