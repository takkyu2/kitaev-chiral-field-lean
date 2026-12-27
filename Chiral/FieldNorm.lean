module

public import Chiral.Denominator

/-!
# Extensive bounds for the two- and three-field matrices
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

section Bounds

variable {d : Type} [Fintype d] [DecidableEq d] {P R U V W : Op d} {u v : ℝ}

theorem bounded_mul (hu : ‖U‖ ≤ u) (hv : ‖V‖ ≤ v) : ‖U*V‖ ≤ u*v :=
  (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem second_le (hp : IsStarProjection P) (R U V : Op d) :
    ‖second P R U V‖ ≤ ‖U‖ * ‖R‖ * ‖V‖ := by
  rw [second,mul_assoc P U,mul_assoc P]
  exact (compress_norm hp _).trans (bounded_mul (norm_mul_le _ _) le_rfl)

theorem cubic_le (hp : IsStarProjection P) (R U V W : Op d) :
    ‖cubic P R U V W‖ ≤ ‖U‖ * ‖R‖ * ‖V‖ * ‖R‖ * ‖W‖ := by
  rw [cubic,mul_assoc P U,mul_assoc P,mul_assoc P,mul_assoc P]
  exact (compress_norm hp _).trans
    (bounded_mul (bounded_mul (bounded_mul (norm_mul_le _ _) le_rfl) le_rfl) le_rfl)

end Bounds

theorem ends_norm (i : Site L) (a : Axis) : ‖ends i a‖ ≤ 2 := by
  exact (norm_add_le _ _).trans (by rw [norm_σ,norm_σ]; norm_num)

theorem six_le {f : Axis → Axis → Axis → Obs L} {C : ℝ} (hf : ∀ a b c, ‖f a b c‖ ≤ C) :
    ‖six f‖ ≤ 6*C := by
  have he : six f = f 0 1 2 + f 0 2 1 + (f 1 0 2 + f 1 2 0) + (f 2 0 1 + f 2 1 0) := by
    simp [six,Fin.sum_univ_three,distinct]
  have hh {a b : Obs L} {u v : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ v) :
      ‖a+b‖ ≤ u+v := (norm_add_le _ _).trans (add_le_add ha hb)
  rw [he]
  exact (hh (hh (hh (hf _ _ _) (hf _ _ _)) (hh (hf _ _ _) (hf _ _ _)))
    (hh (hf _ _ _) (hf _ _ _))).trans_eq (by ring)

theorem field2_le (hL : 2 < L) {R : Obs L} (hr : ∀ s, Commute R (W s)) (a : Axis) :
    ‖second (flat L) R (component L a) (component L a)‖ ≤ 4 * (L:ℝ)^2 * ‖R‖ := by
  rw [second_local hL hr]
  have hu (r : Cell L) :
      ‖second (flat L) R (edgeField a r) (edgeField a r)‖ ≤ 2 * ‖R‖ * 2 := by
    apply (second_le (flat_proj _) _ _ _).trans
    have hh : ‖edgeField a r‖ ≤ 2 := ends_norm _ _
    gcongr
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun r _ => hu r).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Cell,Fintype.card_prod,ZMod.card,
    nsmul_eq_mul,Nat.cast_mul]
  ring

theorem field3_le (hL : 2 < L) {R : Obs L} (hr : ∀ s, Commute R (W s)) :
    ‖tri R‖ ≤ 96 * (L:ℝ)^2 * ‖R‖^2 := by
  rw [tri_local hL hr]
  have hu (i : Site L) (a b c : Axis) :
      ‖cubic (flat L) R (ends i a) (ends i b) (ends i c)‖ ≤ 2 * ‖R‖ * 2 * ‖R‖ * 2 := by
    apply (cubic_le (flat_proj _) _ _ _ _).trans
    gcongr <;> exact ends_norm _ _
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => six_le (hu i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,card_sites,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

end Coupled
end Kitaev
