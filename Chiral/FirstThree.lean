module

public import Chiral.Multiplier
public import Chiral.PhysicalCompare

/-!
# Operator norm control on the first three rows of a spectral multiplier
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

abbrev Idx (d : Type) [Fintype d] := Fin (Fintype.card d)
variable {i j : Idx d}

omit [DecidableEq d] in
theorem pure_times (F : Frame d) (i j : Idx d) :
    pure (F i) * pure (F j) = if i = j then pure (F j) else 0 := by
  conv_lhs => rhs; rw [pure]
  rw [mul_vecMulVec,pure_action_frame]
  split <;> simp [pure]

omit [DecidableEq d] in
theorem pure_proj (F : Frame d) (i : Idx d) : IsStarProjection (pure (F i)) :=
  ⟨by unfold IsIdempotentElem; rw [pure_times,ite_eq_left rfl],(pure_hermitian _).eq⟩

omit [DecidableEq d] in
theorem first_mul (F : Frame d) (i : Idx d) :
    band F * pure (F i) = if i.val < 3 then pure (F i) else 0 := by
  rw [band,Finset.sum_mul,Finset.sum_eq_single i]
  · split <;> simp [pure_times]
  · intro k _ hki
    split <;> simp [pure_times,hki]
  · simp

omit [DecidableEq d] in
theorem mul_first (F : Frame d) (i : Idx d) :
    pure (F i) * band F = if i.val < 3 then pure (F i) else 0 := by
  have he := congrArg star (first_mul F i)
  rwa [star_mul,show star (band F) = band F from band_hermitian _,
    apply_ite star,show star (pure (F i)) = pure (F i) from pure_hermitian _,star_zero] at he

theorem bottom_rows (hd : 3 ≤ Fintype.card d) (hs : ∀ i : Idx d, i.val < 3 →
    ‖pure (F i) * X‖ ≤ s) : ‖band F * X‖ ≤ 3*s := by
  let e : {i : Idx d // i.val < 3} ≃ Fin 3 :=
    ⟨fun i => ⟨i.1.val,i.2⟩, fun i => ⟨⟨i.val,lt_of_lt_of_le i.isLt hd⟩,i.isLt⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc : (Finset.univ.filter (fun i : Idx d => i.val < 3)).card = 3 := by
    rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_fin]
  rw [band,← Finset.sum_filter,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i h => hs i (Finset.mem_filter.mp h).2)).trans_eq
  rw [Finset.sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]

theorem bottom_cols (hd : 3 ≤ Fintype.card d) (hs : ∀ i : Idx d, i.val < 3 →
    ‖X * pure (F i)‖ ≤ s) : ‖X * band F‖ ≤ 3*s := by
  rw [← norm_star,star_mul,show star (band F) = band F from band_hermitian _]
  apply bottom_rows hd
  intro i hi
  simpa only [star_mul,show star (pure (F i)) = pure (F i) from pure_hermitian _] using
    (norm_star (X * pure (F i))).le.trans (hs i hi)

theorem apart (hh : H.IsHermitian) (hgap : g ≤ E H 4 - E H 3)
    (hi : i.val < 3) (hj : ¬ j.val < 3) : g ≤ val H j - val H i := by
  apply hgap.trans
  exact sub_le_sub (E_mono hh (by norm_num) (by omega) j.isLt)
    (E_mono hh (Nat.succ_pos _) hi (by omega))

def spectral (F : Frame d) (w : Idx d → ℝ) := ∑ i, w i • pure (F i)

theorem spectral_le (F : Frame d) {w : Idx d → ℝ} (hs : 0 ≤ s)
    (h : ∀ i, |w i| ≤ s) : ‖spectral F w‖ ≤ s := by
  have he (i : Idx d) : spectral F w *ᵥ (F i).ofLp = w i • (F i).ofLp := by
    simp [spectral,sum_mulVec,Matrix.smul_mulVec,pure_action_frame,smul_ite]
  have hh : star (spectral F w) = spectral F w := by
    simp only [spectral,star_sum,star_smul,star_trivial,
      show ∀ i : Idx d, star (pure (F i)) = pure (F i) from fun _ => pure_hermitian _]
  apply le_of_sq_le_sq _ hs
  rw [sq,← CStarRing.norm_star_mul_self,CStarAlgebra.norm_le_iff_le_algebraMap _
    (sq_nonneg _) (star_mul_self_nonneg _),Algebra.algebraMap_eq_smul_one,hh,← sub_nonneg]
  apply diagonal_nonneg F
  intro i
  refine ⟨s^2-(w i)^2,sub_nonneg.mpr (sq_le_sq.mpr ((h i).trans (le_abs_self _))),?_⟩
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,← mulVec_mulVec,he,
    Matrix.mulVec_smul,he,smul_smul,sub_smul,sq (w i)]

end Thermal
end Kitaev
