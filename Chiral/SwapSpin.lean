module

public import Chiral.SwapPatch
public import Chiral.PlaneLive

/-!
# Patch comparison in the same spin sector at two couplings
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}


set_option synthInstance.maxSize 1024

abbrev cov (g : Gauge L) (x y κ : ℝ) := occupation (matrix g x y κ)
abbrev doubled (L : ℕ) := Space L ⊕ Space L

theorem vacuum_patch (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hp : Slice g x y κ P) (hn : P ≠ 0)
    (ha : Near a) (hb : Near b) (ht : τ ≠ 0) (hq : Slice g a b τ Q) (ho : Q ≠ 0)
    (he : 0 ≤ ε) (hv : ∀ i j, ‖cov g x y κ i j-cov g a b τ i j‖ ≤ ε)
    {I : Finset (Pin L)} {V : Op (doubled L)}
    (hV : Commute (Swap.grade (Space L)) V) (hs : Soft.Small (gamma leg) I 0 V) :
    ‖mean (plus Q) V-mean (plus P) V‖ ≤ 4*(I.card:ℝ)^2*ε*‖V‖ := by
  have hu := (hp.present hn).1
  have h₁ := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl hu hx hy hk)
  have h₂ := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl hu ha hb ht)
  have hc := sector_herm g
  have hw : Commute (sector g) (star (leg (.inl 0))) := by
    have hh := congrArg star (leg_sector g (.inl 0)).eq
    rwa [star_mul,star_mul,hc.star_eq] at hh
  have hf := Soft.atom_plus hq.proj (hq.rank_one hL hl ho)
  exact (gamma_graded (legs L)).patch_bound hV h₁ h₂
    (plus_state hp.proj (hp.rank_one hL hl hn)) (plus_state hq.proj (hq.rank_one hL hl ho))
    (plus_kill (clamp_support (sector_proj _) (form_sector _ _) (hp.counts hn)).2.2)
    (plus_kill (clamp_support (sector_proj _) (form_sector _ _) (hq.counts ho)).2.2)
    (fun i hi => cross_zero.mp (hs i hi)) (fun i j _ _ => hv i j) he (both_plus hp.support)
    (fun i => both_gamma hc i (leg_sector _ _)) (both_grade _) hf.proj.isSelfAdjoint
    (gamma_support (legs L) h₂ _ hw (hq.counts ho)) (hf.compress V)

def testJet (g : Gauge L) (p : Cell L) (i j : Pin L) (X : Obs L) :=
  Soft.grad (gamma leg j) 1 (Soft.grad (gamma leg i) 0 (Soft.input g p X))

theorem jet_patch (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hp : Slice g x y κ P) (hn : P ≠ 0)
    (ha : Near a) (hb : Near b) (ht : τ ≠ 0) (hq : Slice g a b τ Q) (ho : Q ≠ 0)
    (he : 0 ≤ ε) (hv : ∀ i j, ‖cov g x y κ i j-cov g a b τ i j‖ ≤ ε)
    (hr : r < L/2) (hX : Local (p,false) r X) (i j : Pin L) :
    ‖mean (plus Q) (testJet g p i j X)-mean (plus P) (testJet g p i j X)‖ ≤
      16*((pins p r).card:ℝ)^2*ε*‖X‖ := by
  have hf := gamma_graded (legs L)
  have hh := Soft.input_test hL hr hX g
  have hd := Soft.grad_parity (cross_one.mpr (hf.neg j)).symm
    (Soft.grad_parity (cross_one.mpr (hf.neg i)).symm hh.parity)
  have hs := (hh.small.derive hf i).derive hf j
  rw [add_zero,show (1:Bit)+1 = 0 by decide] at hd hs
  apply (vacuum_patch hL hl hx hy hk hp hn ha hb ht hq ho he hv (cross_zero.mp hd) hs).trans
  have hb' : ‖testJet g p i j X‖ ≤ 4*‖X‖ := by
    have h₀ (k : Pin L) (e : Bit) (V : Op (doubled L)) :
        ‖Soft.grad (gamma leg k) e V‖ ≤ 2*‖V‖ := by
      rw [Soft.grad_def]
      apply (norm_sub_le _ _).trans
      rw [norm_smul,Soft.unit_sign,one_mul]
      apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
      rw [Matter.unit_norm (hf.gen _).unit,one_mul,mul_one,two_mul]
    apply (h₀ j _ _).trans
    have hu := (h₀ i 0 (Soft.input g p X)).trans (mul_le_mul_of_nonneg_left
      (Soft.input_norm _ _ _) (by norm_num))
    linarith
  rw [show 16*((pins p r).card:ℝ)^2*ε*‖X‖ =
    4*((pins p r).card:ℝ)^2*ε*(4*‖X‖) by ring]
  exact mul_le_mul_of_nonneg_left hb' (by positivity)

end PlaneSpin
end Kitaev
