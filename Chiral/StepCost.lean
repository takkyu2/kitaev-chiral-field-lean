module

public import Chiral.BandDressing
public import Chiral.Taylor
public import Chiral.Twirl

/-!
# A volume-dependent quadratic error for one short unitary step
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}
variable {K U V Q : Op d} {D : Frame d}

def linearBill (b : ℝ) := b+2*b*b
def quadraticBill (b : ℝ) := 2*b*b+2*b*b*b

theorem flow_dist (hu : star U = -U) (H : Op d) :
    ‖flow U 1 H - H‖ ≤ 2*‖H‖*‖U‖ := by
  rw [duhamel,add_sub_cancel_left]
  simpa only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,div_one] using
    (tail_le hu (bracket H U) 0).trans
      (by simpa using bracket_le H U : ‖bracket H U‖/((0+1).factorial:ℝ) ≤ _)

theorem flow_diff (hu : star U = -U) (ha : ‖H‖ ≤ b)
    (hv : ‖V‖ ≤ b*t) (hw : ‖U‖ ≤ b*t) :
    ‖flow U 1 (H+V) - H‖ ≤ linearBill b*t := by
  rw [flow_add,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [flow_norm hu]
  apply (add_le_add (flow_dist hu _) hv).trans
  have := (norm_nonneg H).trans ha
  exact (add_le_add_left (by gcongr : 2*‖H‖*‖U‖ ≤ 2*b*(b*t)) _).trans_eq
    (by unfold linearBill; ring)

theorem flow_rest (hu : star U = -U) (ha : ‖H‖ ≤ b)
    (hv : ‖V‖ ≤ b*t) (hw : ‖U‖ ≤ b*t) :
    ‖flow U 1 (H+V) - H - (V + bracket H U)‖ ≤ quadraticBill b*t^2 := by
  have hr : flow U 1 (H+V) - H - (V + bracket H U) =
      flow U 1 V - V + Frequency.tail U (bracket (bracket H U) U) 1 := by
    rw [flow_add,duhamel U H,tail_step]
    norm_num [Nat.factorial]
    abel
  rw [hr]
  apply (norm_add_le _ _).trans
  have hl := tail_le hu (bracket (bracket H U) U) 1
  norm_num [Nat.factorial] at hl
  apply (add_le_add (flow_dist hu _) hl).trans
  have hx : ‖bracket (bracket H U) U‖ ≤ 2*(2*‖H‖*‖U‖)*‖U‖ :=
    (bracket_le _ _).trans (by gcongr; exact bracket_le _ _)
  have hb := (norm_nonneg H).trans ha
  have ht := (norm_nonneg V).trans hv
  apply le_trans (b := 2*(b*t)*(b*t) + 2*(2*b*(b*t))*(b*t)/2)
  · apply add_le_add (by gcongr)
    exact div_le_div_of_nonneg_right (hx.trans (by gcongr)) (by norm_num)
  unfold quadraticBill
  exact le_of_eq (by ring)

end Thermal
end Kitaev
