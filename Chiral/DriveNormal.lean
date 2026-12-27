module

public import Chiral.DriveAnchor
public import Chiral.DriveTail
public import Chiral.RoundData

/-!
# Unitary equivalence to the three interactions used by the spectral iteration
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

open Thermal
variable {M : Setting}

open Iteration

theorem first_expansion (H X U Y : Obs L) (hd : X + bracket H U = Y) (B : Obs L) :
    Frequency.flow U 1 (H+X+B) = H+B + Y + y₂ X Y U + y₃ X Y U + bracket B U +
      (fourth H X U + Frequency.tail U (b₂ B U) 1) := by
  rw [flow_add,expand_exact hd,duhamel,Frequency.tail_step U (bracket B U) 0]
  norm_num [Nat.factorial,b₂]
  abel

namespace Setting
variable (M) (s : Cell L → ℝ)

def filteredFirst := slow M.x M.y cutEnergy (firstSum s M.J M.h)
def quadratic := y₂ (firstSum s M.J M.h) (M.filteredFirst s) (M.turner s)
def cubic := y₃ (firstSum s M.J M.h) (M.filteredFirst s) (M.turner s)

theorem raw₂_sum : (∑ p, rawTwo M.x M.y M.J M.h s p) = M.quadratic s := by
  rw [show M.quadratic s = bicom M.x M.y cutEnergy (firstSum s M.J M.h)
    (firstSum s M.J M.h) from rfl,firstSum,bicom_sum1]
  rfl

theorem raw₃_sum : (∑ p, rawThree M.x M.y M.J M.h s p) = M.cubic s := by
  rw [show M.cubic s = tricom M.x M.y cutEnergy (firstSum s M.J M.h)
    (firstSum s M.J M.h) (firstSum s M.J M.h) from rfl,firstSum,tricom_sum1]
  rfl

theorem adjusted_sum : (∑ p, adjusted M.x M.y M.J M.h s p) =
    M.quadratic s + M.cubic s - ∑ p, deduction M.x M.y M.J M.h s p := by
  simp only [adjusted,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum,
    balance_sum,M.raw₂_sum,M.raw₃_sum,smul_zero,sub_zero]

theorem comm_sum : (∑ p, M.commCell s p) = bracket (M.extraSum s) (M.turner s) := by
  simp only [commCell,bracket,extraSum,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem switch_sum (D : Frame (Space L)) :
    (∑ p, M.switch D s p) = M.filteredFirst s - ∑ p, M.gate D s p := by
  simp only [Setting.switch,filteredFirst,firstSum,slow,Frequency.channel,act_sum,
    Finset.sum_sub_distrib]

theorem normal_form (D : Frame (Space L)) :
    Frequency.flow (M.turner s) 1 (put M.drive.path s) =
      exactH L M.ax M.ay M.mass + ∑ p, M.gate D s p + ∑ p, M.sourceCell D s p +
        M.tailTerm s := by
  have hd : firstSum s M.J M.h + bracket (exactH L M.x M.y 0) (M.turner s) =
      M.filteredFirst s := commutator_equation (static_all _ _ _) (chosen_diag _ _ _) _ _
  have he : (∑ p, M.sourceCell D s p) = (M.quadratic s+M.cubic s -
      ∑ p, deduction M.x M.y M.J M.h s p) + (bracket (M.extraSum s) (M.turner s) +
        (M.filteredFirst s - ∑ p, M.gate D s p)) := by
    simp only [sourceCell,Finset.sum_add_distrib,blur_total,M.adjusted_sum,M.comm_sum,M.switch_sum]
  rw [M.path_sum,first_expansion _ _ _ _ hd,he,M.extra_sum]
  unfold quadratic cubic tailTerm extraSum
  abel

theorem equivalence (D : Frame (Space L)) {Y : Cell L → Obs L}
    (he : M.tailTerm s = ∑ p, Y p) :
    Related (put M.drive.path s)
      (exactH L M.ax M.ay M.mass + ∑ p, M.gate D s p + ∑ p, (M.sourceCell D s p+Y p)) := by
  apply Related.flow (turn_skew M s) (star_zero ℂ)
  rw [M.normal_form s D,he,Finset.sum_add_distrib,zero_smul,add_zero,add_assoc]

end Setting

end PlaneSpin
end Kitaev
