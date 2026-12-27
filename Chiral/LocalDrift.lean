module

public import Chiral.StepBand
public import Chiral.Indist
public import Chiral.CutoffMap
public import Chiral.DriftCross

/-!
# Localizing the continuation generator for one finite-range spin term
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

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ}
def localGen (V : Obs L) (D : Frame (Space L)) (v : ℝ) (n : ℕ) (i : Site L) (W : Obs L) :=
  Propagation.cut i n (drift V D (width (v+1) n) W)

theorem local_test (hh : V.IsHermitian) (hv : Speed V 1 v)
    (hw : Local i 1 W) (n : ℕ) (t : ℝ) :
    ‖loss i n (evolve V t W)‖ ≤ 8 * L^2 * ‖W‖ * exp (v*|t|-n) := by
  apply (loss_bracket i n _).trans
  have he (j) (hj : j ∈ (region i.1 n)ᶜ) :
      ‖bracket (Pauli.gen j) (evolve V t W)‖ ≤ 2 * ‖W‖ * exp (v*|t|-n) := by
    have h : (n:ℝ)+1 ≤ rad i.1 j.1.1 := by
      rw [Finset.mem_compl,region_mem] at hj
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hj)
    apply (cone hh hv zero_le_one hw t j).trans
    rw [Nat.cast_one,one_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have hc : (((region i.1 n)ᶜ.card):ℝ) ≤ 4 * L^2 := by
    have h : Fintype.card (Pauli.Index (Site L)) = 4*L^2 := by
      change Fintype.card (Site L × Bool) = _
      rw [Fintype.card_prod,card_sites,Fintype.card_bool]; ring
    exact_mod_cast (Finset.card_le_univ _).trans_eq h
  apply (Finset.sum_le_card_nsmul _ _ _ he).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*‖W‖ * exp (v*|t|-n))).trans_eq
    (by ring)

theorem gen_error (hh : V.IsHermitian) (hf : Diagonalizes V D)
    (hv : Speed V 1 v) (hn : 0 < n) (hw : Local i 1 W) :
    ‖drift V D (width (v+1) n) W - localGen V D v n i W‖ ≤
      16*L^2 * ‖W‖ * exp (-((n:ℝ)/2)) := by
  have hb := width_pos (v+1) (by exact_mod_cast hn : 0 < (n:ℝ))
  have ht := drift_light hh hf hb (loss i n) hv.nonneg (by positivity) (local_test hh hv hw n)
  apply ht.trans
  have he := light_rate (v+1) (Nat.cast_nonneg n)
  rw [show 2 * (8 * (L:ℝ)^2 * ‖W‖) = 16 * L^2 * ‖W‖ by ring]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

theorem gen_skew (V : Obs L) (D : Frame (Space L)) (v : ℝ) (n : ℕ) (i : Site L)
    (hw : W.IsHermitian) :
    star (localGen V D v n i W) = -localGen V D v n i W := by
  rw [localGen,← (cut_spec _ _ _).2.2.2,drift_skew _ _ _ hw,map_neg]

end Thermal
end Kitaev
