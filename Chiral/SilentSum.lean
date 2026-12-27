module

public import Chiral.SilentRead

/-!
# All-site formula for a real physical jet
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

def pulse (u : Dye L) (c : Bool) (p : Cell L) :=
  (Wick.tone c (paint u p):ℂ)
def flag (g : Gauge L) (u : Dye L) (c : Bool) (p : Cell L) := pulse u c p*phaseFix g p
def sectorRaw (g : Gauge L) (Q X : Obs L) (b : Bool) (p q : Cell L) :=
  mean (plus (averageState Q)) (testJet g 0 (Wick.point (p,b)) (Wick.point (q,b)) X)

omit [NeZero L] in
theorem pulse_le (u : Dye L) (c : Bool) (p : Cell L) : ‖pulse u c p‖ ≤ 1 := by
  unfold pulse Wick.tone; split_ifs <;> norm_num

omit [NeZero L] in
theorem phase_unit (hp : periodic g) (p : Cell L) : ‖phaseFix g p‖ = 1 := by
  have he := congrArg norm (phase_sq hp p)
  rw [norm_mul,norm_one] at he
  nlinarith only [he,norm_nonneg (phaseFix g p)]

omit [NeZero L] in
theorem flag_le (hp : periodic g) (u : Dye L) (c : Bool) (p : Cell L) :
    ‖flag g u c p‖ ≤ 1 := by
  rw [flag,norm_mul,phase_unit hp,mul_one]; exact pulse_le _ _ _

theorem rail_form (hp : periodic g) (u : Dye L) (b c : Bool) :
    railBlock g (realLeg u b c) =
      Soft.evalRow (fun p : Cell L => gamma leg (Wick.point (p,b))) (flag g u c) := by
  have hv : waveSum (rails g) (realLeg u b c) =
      ∑ p : Cell L, flag g u c p • leg (Wick.point (p,b)) := by
    rw [waveSum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    have he : paint u (0:Cell L) = 0 := by simp [paint]
    cases b <;> simp [realLeg,pattern,he,rails,flag,pulse,smul_smul]
  have hs (p) : star (flag g u c p) = flag g u c p := by
    rw [flag,star_mul',phase_star hp,pulse,Complex.star_def,Complex.conj_ofReal]
  rw [railBlock,offBlock,hv,Soft.evalRow]
  ext i j
  cases i <;> cases j <;> simp only [gamma,star_sum,star_smul,hs,
    Matrix.sum_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.smul_apply,Matrix.zero_apply,smul_zero,Finset.sum_const_zero]

theorem real_sum (hp : periodic g) (u : Dye L) (b c d : Bool) (Q X : Obs L) :
    physicalJet g Q (realLeg u b c) (realLeg u b d) X =
      ∑ p, ∑ q, (flag g u c p*flag g u d q)*sectorRaw g Q X b p q := by
  rw [physicalJet,rail_form hp,rail_form hp,← Soft.contract_eq,← Soft.contract_eq]
  simp only [Soft.contract,map_sum,map_smul,Finset.smul_sum,mean_sum,mean_smul,testJet,
    sectorRaw]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem raw_swap (g : Gauge L) (Q X : Obs L) (b : Bool) (p q : Cell L) :
    sectorRaw g Q X b p q = -sectorRaw g Q X b q p := by
  rw [sectorRaw,sectorRaw,raw_skew,mean_neg]

end PlaneSpin
end Kitaev
