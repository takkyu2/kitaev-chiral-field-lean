module

public import Chiral.Route

/-!
# Transport of compressed observables along a near and a far segment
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

theorem sandwich_close (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (ha : ‖Q-P‖ ≤ a) (X : Op d) :
    ‖Q*X*Q‖ ≤ ‖P*X*P‖ + 2*a*‖X‖ := by
  have ht : Q*X*Q = P*X*P + ((Q-P)*X*Q + P*X*(Q-P)) := by noncomm_ring
  rw [ht]
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  apply (norm_add_le _ _).trans
  have hu := (proj_right hq _).trans ((norm_mul_le (Q-P) X).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg X)))
  have hv := (norm_mul_le (P*X) (Q-P)).trans
    (mul_le_mul (proj_left hp X) ha (norm_nonneg _) (norm_nonneg X))
  exact (add_le_add hu hv).trans_eq (by ring)

theorem transport_sandwich (hu : U ∈ unitary (Op d)) (hv : V ∈ unitary (Op d))
    (hx : Commute V X) (P : Op d) :
    ‖dress V (dress U P) * X * dress V (dress U P)‖ =
      ‖P * dress (star U) X * P‖ := by
  have h : dress V X = X := by rw [dress,hx.eq,mul_assoc,hv.2,mul_one]
  rw [← norm_dress hu (P * dress (star U) X * P),dress_mul hu,dress_mul hu,dress_cancel hu,
    ← norm_dress hv (dress U P * X * dress U P),dress_mul hv,dress_mul hv,h]

theorem step_together (hv : V ∈ unitary (Op d))
    (ha : ‖Q-dress U P‖ ≤ a) (hb : ‖X-dress V Q‖ ≤ b) :
    ‖X-dress V (dress U P)‖ ≤ a+b := by
  rw [add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (dress V Q) _).trans
  rw [← dress_sub,norm_dress hv]
  exact add_le_add hb ha

theorem pull_center (hu : U ∈ unitary (Op d)) (X : Op d) (z : ℂ) :
    dress (star U) (X-z • (1:Op d)) = dress (star U) X - z • (1:Op d) := by
  rw [dress_sub,dress_smul,dress_one (star_unit hu)]

theorem near_proj (hu : U ∈ unitary (Op d)) (hp : IsStarProjection P) :
    IsStarProjection (dress U P) := by
  constructor
  · change dress U P * dress U P = _
    rw [← dress_mul hu,hp.isIdempotentElem.eq]
  · change star (dress U P) = _
    rw [dress,star_mul,star_mul,star_star,show star P = P from hp.isSelfAdjoint,mul_assoc]

theorem transfer [Nonempty d] (hu : U ∈ unitary (Op d)) (hv : V ∈ unitary (Op d))
    (hq : IsStarProjection Q) (ha : ‖Q-dress V (dress U (band F))‖ ≤ a)
    (hx : Commute V X) (z : ℂ)
    (he : ‖band F * dress (star U) X * band F - z • band F‖ ≤ s * ‖dress (star U) X‖) :
    ∃ c : ℂ, ‖Q * X * Q - c • Q‖ ≤ (2*s+4*a)*‖X‖ := by
  obtain ⟨R,hr⟩ := band_nonempty F
  let c := mean R (dress (star U) X)
  have hc : ‖c‖ ≤ ‖X‖ := (norm_mean_le hr.1 _).trans_eq (norm_dress (star_unit hu) _)
  have hb : ‖X - c • (1:Op d)‖ ≤ 2*‖X‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_one,mul_one,two_mul]
    exact add_le_add_right hc _
  have hh : Commute V (X-c • (1:Op d)) :=
    hx.sub_right ((Commute.one_right _).smul_right _)
  have ht := sandwich_close (near_proj hv (near_proj hu (band_proj F))) hq ha
    (X-c • (1:Op d))
  rw [transport_sandwich hu hv hh,pull_center hu,mul_sub Q,sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,mul_one,hq.isIdempotentElem.eq] at ht
  refine ⟨c,ht.trans ?_⟩
  have hs := remove_band hr he
  rw [norm_dress (star_unit hu)] at hs
  have hn := (norm_nonneg _).trans ha
  exact (add_le_add hs (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*a))).trans_eq
    (by ring)

end Thermal
end Kitaev
