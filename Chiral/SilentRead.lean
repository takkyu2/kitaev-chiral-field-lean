module

public import Chiral.SilentPattern
public import Chiral.SilentPair

/-!
# Exact physical readout and the two real probe waves of the translated nodal test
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

def railBlock (g : Gauge L) (k : Site L → ℝ) := offBlock (waveSum (rails g) k)
def physicalJet (g : Gauge L) (Q : Obs L) (k l : Site L → ℝ) (X : Obs L) :=
  mean (plus (averageState Q)) (Soft.grad (railBlock g l) 1
    (Soft.grad (railBlock g k) 0 (Soft.input g 0 X)))

theorem Guard.extension (h : Guard g f (home L) (away L)) (hc : Commute X (watcher g f (home L) (away L))) :
    Soft.input g 0 X = extend (wave_unit (rail_legs h.per) h.center.2.1) (compressAt g X) := by
  apply same_extension
  have he := (h.compressed hc).eq
  have hp : phaseFix g (far 0) ≠ 0 :=
    (mul_ne_zero_iff.mp ((phase_sq h.per (far 0)).trans_ne one_ne_zero)).1
  apply smul_right_injective (M := Obs L) (mul_ne_zero Complex.I_ne_zero hp)
  simp only [Wick.pivot,arrow,attach,rails,Wick.point,Bool.false_eq_true,ite_false,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul] at he
  exact he

theorem physical_read {U W : Obs L} (hp : IsStarProjection Q) (hz : sector g * Q = Q)
    (hu : Commute U Q) (hw : Commute W Q) (X : Obs L) :
    mean (averageState Q) (pairD U W (compressAt g X)) = readout Q U W X := by
  have hh : Q * sector g = Q := by
    have he := congrArg star hz
    rwa [star_mul,hp.isSelfAdjoint.star_eq,(sector_herm _).star_eq] at he
  have ht : Q * compressAt g X * Q = Q * X * Q := by
    rw [compressAt,← mul_assoc,← mul_assoc,hh,mul_assoc _ (sector g),hz]
  rw [readout,← ht,pair_sandwich hu hw,mean_average hp]

theorem Guard.read (h : Guard g f (home L) (away L))
    (hc : Commute X (watcher g f (home L) (away L))) (hq : VacuumBlock g 1 1 Q)
    (hk : ∀ i, f i * k i = 0) (hl : ∀ i, f i * l i = 0)
    (hu : Commute (induce (rails g) f k) Q) (hw : Commute (induce (rails g) f l) Q) :
    physicalJet g Q k l X = 4*readout Q (induce (rails g) f k) (induce (rails g) f l) X := by
  have hz := ((hq.2.2 Q).mp hq.1.isIdempotentElem.eq).1
  rw [physicalJet,h.extension hc,railBlock,railBlock,
    bridge_pair _ (attach_real (rail_legs h.per) hk) (attach_real (rail_legs h.per) hl)]
  exact congrArg ((4:ℂ) * ·) (physical_read hq.1 hz hu hw X)

theorem off_difference (g : Gauge L) (k l : Site L → ℝ) :
    railBlock g (k-l) = railBlock g k-railBlock g l := by
  have he : waveSum (rails g) (k-l) = waveSum (rails g) k-waveSum (rails g) l := by
    simp [waveSum,sub_smul,Finset.sum_sub_distrib]
  ext a b
  cases a <;> cases b <;> simp [railBlock,he,offBlock]

theorem off_scale (g : Gauge L) (u : ℝ) (k : Site L → ℝ) :
    railBlock g (u • k) = (u:ℂ) • railBlock g k := by
  simp [railBlock,wave_scale,offBlock,fromBlocks_smul]

theorem physical_repeat (hp : periodic g) (Q : Obs L) (k : Site L → ℝ) (X : Obs L) :
    physicalJet g Q k k X = 0 := by
  let K := railBlock g k
  have hh : K*K = ((∑ i, (k i)^2 : ℝ):ℂ) • (1:Op (Space L ⊕ Space L)) := by
    have ht := wave_product (rail_legs hp).dual k
    rw [← wave_star,star_star] at ht
    simp only [K,railBlock,offBlock,fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add,
      wave_product (rail_legs hp),ht]
    rw [← fromBlocks_one,fromBlocks_smul,smul_zero]
  have hc : Commute (K*K) (Soft.input g 0 X) := by rw [hh]; exact (Commute.one_left _).smul_left _
  have hx : Soft.grad K 1 (Soft.grad K 0 (Soft.input g 0 X)) = 0 := by
    simp only [Soft.grad_def,sign₂,one_ne_zero,ite_false,ite_true,neg_smul,one_smul,
      sub_neg_eq_add,mul_sub,sub_mul,← mul_assoc]
    rw [hc.eq,mul_assoc _ K K]; abel
  unfold physicalJet
  rw [hx,mean,mul_zero,trace_zero]

theorem Guard.quiet {u : Dye L} {t : ℝ} (h : Guard g (t • silentLeg u) (home L) (away L))
    (ht : 0 < t) (hc : Commute X (watcher g (t • silentLeg u) (home L) (away L))) (Q : Obs L) :
    physicalJet g Q (realLeg u false false) (realLeg u false true) X = 0 := by
  have he : Commute (railBlock g (t • silentLeg u)) (Soft.input g 0 X) := by
    rw [h.extension hc]; exact off_comm _ _
  have hv := he.eq
  rw [off_scale,silent_expand,off_difference,Matrix.smul_mul,Matrix.mul_smul] at hv
  have hs := smul_right_injective (M := Op (Space L ⊕ Space L)) (Complex.ofReal_ne_zero.mpr ht.ne') hv
  rw [sub_mul,mul_sub] at hs
  have hu : Soft.grad (railBlock g (realLeg u false false)) 0 (Soft.input g 0 X) =
      Soft.grad (railBlock g (realLeg u false true)) 0 (Soft.input g 0 X) := by
    simp only [Soft.grad_def,sign₂,ite_true,one_smul]
    linear_combination (norm := abel) hs
  rw [physicalJet,hu]
  exact physical_repeat h.per Q _ _

end PlaneSpin
end Kitaev
