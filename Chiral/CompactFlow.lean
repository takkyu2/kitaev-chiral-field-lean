module

public import Chiral.ChainBand

/-!
# A single unitary family on the entire compact time interval
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}
variable {M : unitInterval → Obs L} {A : unitInterval → Obs L} {i j : unitInterval}

structure Family (M A : unitInterval → Obs L) (f : ℕ → ℝ) (b : ℝ) : Prop where
  start : A 0 = 1
  intertwine : ∀ i, M i = dress (A i) (M 0)
  pair : ∀ i j : unitInterval, i ≤ j → Control (A j*star (A i)) f b ((j:ℝ)-i)

theorem Steps.family (hs : Steps M f b) : ∃ A, Family M A f b := by
  classical
  choose B hB using hs.chain
  let l : Filter (unitInterval → Obs L) := map B atTop
  have hc : IsCompact {A : unitInterval → Obs L | ∀ i, A i ∈ Metric.closedBall (0:Obs L) 1} :=
    isCompact_pi_infinite (s := fun _ : unitInterval => Metric.closedBall (0:Obs L) 1)
      fun _ => isCompact_closedBall _ _
  have hm : ∀ᶠ A in l, ∀ i : unitInterval, A i ∈ Metric.closedBall (0:Obs L) 1 := by
    unfold l
    rw [eventually_map]
    refine Eventually.of_forall fun S i => ?_
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary ((hB S).2.1 i)]
  obtain ⟨A,_,ha⟩ := hc (f := l) (le_principal_iff.mpr hm)
  let m := 𝓝 A ⊓ l
  have : m.NeBot := ha
  have ht (i : unitInterval) : Tendsto (fun D : unitInterval → Obs L => D i) m (𝓝 (A i)) :=
    ((continuous_apply i).tendsto A).mono_left inf_le_left
  refine ⟨A,?_,?_,?_⟩
  · apply tendsto_nhds_unique_of_eventuallyEq (ht 0) tendsto_const_nhds
    apply Eventually.filter_mono (show m ≤ l from inf_le_right)
    exact eventually_map.mpr (Eventually.of_forall fun S => (hB S).1)
  · intro i
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (((ht i).mul tendsto_const_nhds).mul (ht i).star)
    apply Eventually.filter_mono (show m ≤ l from inf_le_right)
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop ({i} : Finset unitInterval)] with S hS
    exact (hB S).2.2.1 i (Finset.mem_insert_of_mem (hS (by simp)))
  intro i j hij
  apply Control.limit ((ht j).mul (ht i).star) tendsto_const_nhds
  apply Eventually.filter_mono (show m ≤ l from inf_le_right)
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop ({i,j} : Finset unitInterval)] with S hS
  exact (hB S).2.2.2 i (Finset.mem_insert_of_mem (hS (by simp))) j
    (Finset.mem_insert_of_mem (hS (by simp))) hij

namespace Family
variable (h : Family M A f b)
include h

theorem control (i : unitInterval) : Control (A i) f b (i:ℝ) := by
  have hh := h.pair 0 i i.2.1
  simpa only [h.start,star_one,mul_one,show (↑(0:unitInterval):ℝ) = 0 from rfl,sub_zero] using hh

theorem unit (i : unitInterval) : A i ∈ unitary (Obs L) := (h.control i).unit

theorem bound (hij : i ≤ j) : ‖A j - A i‖ ≤ b*((j:ℝ)-i) := by
  apply le_trans _ (h.pair i j hij).close
  have he : (A j * star (A i)-1)*A i = A j-A i := by
    rw [sub_mul,mul_assoc,(h.unit i).1,mul_one,one_mul]
  rw [← he]
  exact (CStarRing.norm_mul_coe_unitary _ ⟨_,h.unit i⟩).le

theorem continuous : Continuous A := by
  apply LipschitzWith.continuous (K := ⟨|b|,abs_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro i j
  change dist (A i) (A j) ≤ |b| * dist (i:ℝ) (j:ℝ)
  rw [dist_eq_norm,Real.dist_eq]
  rcases le_total i j with hij|hij
  · change (i:ℝ) ≤ j at hij
    rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hij)]
    exact (h.bound hij).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hij))
  change (j:ℝ) ≤ i at hij
  rw [abs_of_nonneg (sub_nonneg.mpr hij)]
  exact (h.bound hij).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hij))

end Family

end Continuation
end Kitaev
