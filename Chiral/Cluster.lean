module

public import Chiral.FermiSpin

/-!
# Connected correlations of any mixed state supported in a gapped three-state band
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

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

theorem short_spin (i : Site L) (a : Axis) : Local i 0 (σ i a) :=
  Local.single i a (by simp)

theorem separation_le (i j : Site L) : separation i j ≤ L := by
  unfold separation ringDist
  exact max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
    ((min_le_left _ _).trans (ZMod.val_lt _).le)

theorem short_center (R : Obs L) (i : Site L) (a : Axis) :
    Local i 0 (removeMean R (σ i a)) :=
  (short_spin i a).sub fun k _ b => (Commute.one_left (σ k b)).smul_left _

theorem cluster_raw (hL : 2 ≤ L) (hh : V.IsHermitian) (hf : Diagonalizes V D)
    (hg : 0 < g) (hgap : g ≤ E V 4 - E V 3)
    (hv : Speed V 1 v) (ha : Layer V 1 a) (hr : InBand D R)
    (i j : Site L) (x y : Axis)
    (he : ∃ z : ℂ, ‖band D * σ i x * band D - z • band D‖ ≤ s) :
    ‖connected R i j x y‖ ≤
      factor a g * exp (-(exponent v g * separation i j)) + 12*s := by
  obtain ⟨z,hz⟩ := he
  have hs := (norm_nonneg _).trans hz
  by_cases h : separation i j = 0
  · rw [h,Nat.cast_zero,mul_zero,neg_zero,exp_zero,mul_one]
    exact (connected_bound hr.1 _ _ _ _).trans
      ((factor_ge ha.nonneg hg.le).trans (le_add_of_nonneg_right (by positivity)))
  have hd : 4 ≤ Fintype.card (Space L) := le_trans (by decide) (five_le_dim L hL)
  let A := removeMean R (σ i x)
  have hA : ‖A‖ ≤ 2 := by simpa [A] using remove_norm hr.1 (σ i x)
  have hc := short_center R i x
  have hx : ‖bracket V A‖ ≤ 64*a := by
    apply (local_energy ha hc).trans
    have := ha.nonneg
    exact (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 32*a)).trans_eq (by ring)
  have ht (t : ℝ) : ‖bracket (σ j y) (evolve V t A)‖ ≤
      64 * exp (v*|t|-separation i j) := by
    apply (local_cone hh hv zero_le_one hc (short_spin j y) t).trans
    simp only [norm_σ,Nat.cast_zero,zero_add,one_mul,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right (by change 32*‖A‖ ≤ 64; linarith) (exp_pos _).le
  rw [connected,← remove_mean,← hr.1.compress (band_proj D).isSelfAdjoint hr.2]
  exact (norm_mean_le hr.1 _).trans (decay hd hh hf hg hgap
    (by exact_mod_cast Nat.pos_of_ne_zero h) hA (norm_σ j y) ha.nonneg (remove_band hr hz) hx ht)

theorem scale_decay (hg : 0 < g) (hs : 0 ≤ s) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hv : 0 ≤ r) (hu : r ≤ b) :
    factor a g * exp (-(exponent v g*r)) + 12*(s*exp (-(t*b))) ≤
      (factor a g + 12*s) * exp (-(min (exponent v g) t*r)) := by
  rw [add_mul,← mul_assoc 12]
  have hp : 0 ≤ factor a g := (by norm_num : (0:ℝ) ≤ 2).trans (factor_ge ha hg.le)
  apply add_le_add (mul_le_mul_of_nonneg_left _ hp) (mul_le_mul_of_nonneg_left _ (by positivity))
  · rw [exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hv
  · rw [exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul (min_le_right _ _) hu hv ht

theorem spin_cluster (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ)
    (hf : Diagonalizes (spinH K J h κ L) D)
    (hg : 0 < g) (hgap : g ≤ E (spinH K J h κ L) 4 - E (spinH K J h κ L) 3)
    (hr : InBand D R) (hs : 0 ≤ s) (ht : 0 < t)
    (i j : Site L) (x y : Axis)
    (he : ∃ z : ℂ, ‖band D * σ i x * band D - z • band D‖ ≤ s*exp (-(t*L))) :
    ‖connected R i j x y‖ ≤
      (factor (strength K J h κ) g + 12*s) *
        exp (-(min (exponent (velocity K J h κ) g) t * separation i j)) := by
  have ha := spin_layer L K J h κ
  have hv := spin_speed (L := L) K J h κ
  apply (cluster_raw hL (spinH_hermitian hL _ _ _ _) hf hg hgap hv ha hr i j x y he).trans
  exact scale_decay hg hs ha.nonneg ht.le (by positivity) (by exact_mod_cast separation_le i j)

end Thermal
end Kitaev
