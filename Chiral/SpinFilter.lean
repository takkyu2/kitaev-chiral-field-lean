module

public import Chiral.Coefficients

/-!
# Exact double commutators in a physical low-energy spin block
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ e : ℝ} {B : Frame (Space L)} {V P : Obs L}

theorem microscopic_coefficients (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L)
    (hb : Diagonalizes (exactH L x y κ) B) (hp : IsStarProjection P)
    (hy' : exactH L x y κ * P = e • P) (hv : V.IsHermitian) (hf : flat L * V * flat L = 0)
    {g : ℝ} (hg : 0 < g) (hle : g ≤ barrier) :
    let R := ray L x y κ e
    let U := generator (exactH L x y κ) B g V
    let D := channel (exactH L x y κ) B g V
    D * P = 0 ∧ P * D = 0 ∧ U * P = -(R*V*P) ∧ P * U = P*V*R ∧
    P * y₂ V D U * P = -second P R V V ∧
    P * y₃ V D U * P = cubic P R V V V := by
  let A := exactH L x y κ
  let U := generator A B g V
  let D := channel A B g V
  let R := ray L x y κ e
  let T := offsetH L x y κ e
  have ha : A.IsHermitian := spinH_hermitian (le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL) _ _ _ _
  have hr : star R = R := (nonneg_iff_posSemidef.mp (ray_nonneg hL hl hx hy hm he)).isHermitian
  have ht : T*P = 0 := by rw [show T = exactH L x y κ-e • (1:Obs L) from rfl,sub_mul,Matrix.smul_mul,one_mul,hy',sub_self]
  have ht' : P*T = 0 := by
    have hv' : star T = T := by
      rw [show T = A-e • (1:Obs L) from rfl,star_sub,star_smul,star_one,star_trivial e,
        show star A = A from ha]
    have hu := congrArg star ht
    rwa [star_mul,hp.isSelfAdjoint.star_eq,hv',star_zero] at hu
  have hD : D*P = 0 := vanish hL hl hx hy hm he hb hf hy' hg hle
  have hD' : P*D = 0 := by
    have hu := congrArg star hD
    rwa [star_mul,hp.isSelfAdjoint.star_eq,show star D = D from channel_herm _ _ _ hv,star_zero] at hu
  have hU : U*P = -(R*V*P) := first_order hL hl hx hy hm he hb hf hy' hg hle
  have hU' : P*U = P*V*R := by
    have hu := congrArg star hU
    rwa [star_mul,hp.isSelfAdjoint.star_eq,show star U = -U from generator_skew _ _ _ hv,
      star_neg,star_mul,hp.isSelfAdjoint.star_eq,star_mul,hr,show star V = V from hv,
      mul_neg,neg_inj,← mul_assoc] at hu
  have hE : D = V + bracket T U := by
    rw [show T = A-e • (1:Obs L) from rfl,offset_bracket]
    exact (commutator_equation ha hb _ _).symm
  exact ⟨hD,hD',hU,hU',twice hD hD' hU hU',thrice ht ht' hE hD hD' hU hU'⟩

theorem through_flat (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L) (hp : IsStarProjection P)
    (hy' : exactH L x y κ * P = e • P) (R V : Obs L) :
    second P R V V = P * second (flat L) R V V * P ∧
    cubic P R V V V = P * cubic (flat L) R V V V * P := by
  have hu := near_flat hL hl hx hy hm (he.trans (le_add_of_nonneg_right barrier_pos.le)) hy'
  have hv := congrArg star hu
  rw [star_mul,hp.isSelfAdjoint.star_eq,(flat_proj L).isSelfAdjoint.star_eq] at hv
  constructor
  · simp only [second,← mul_assoc,hv]
    rw [mul_assoc _ (flat L),hu]
  simp only [cubic,← mul_assoc,hv]
  rw [mul_assoc _ (flat L),hu]

theorem field_exchange (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L)
    (hb : Diagonalizes (exactH L x y κ) B) (hp : IsStarProjection P)
    (hy' : exactH L x y κ * P = e • P) (J : ℝ) (h : Triple) {g : ℝ} (hg : 0 < g) (hle : g ≤ barrier) :
    let R := ray L x y κ e
    let V := perturb L J h
    let U := generator (exactH L x y κ) B g V
    let D := channel (exactH L x y κ) B g V
    P * y₂ V D U * P = -(P * (J^2 • second (flat L) R (wrong L) (wrong L) +
      ∑ a : Axis, (h a)^2 • second (flat L) R (component L a) (component L a)) * P) ∧
    P * y₃ V D U * P = P * (J • (∑ a : Axis, (h a)^2 • Coupled.joint R a) -
      product h • ∑ i, six (pathTerm R i)) * P := by
  have hs : 2 < L := lt_of_lt_of_le (by norm_num : 2 < (2:ℕ)^246) hL
  have hc := (microscopic_coefficients hL hl hx hy hm he hb hp hy'
    (perturb_herm hs.le J h) (flat_kill hl J h) hg hle).2.2.2.2
  have hr := ray_flux hL hl hx hy hm he
  obtain ⟨hu,hv⟩ := through_flat hL hl hx hy hm he hp hy' (ray L x y κ e) (perturb L J h)
  dsimp only
  rw [hc.1,hc.2,hu,hv,split_second hl hr,split_cubic hl hr,pulled_tri hs hr]
  exact ⟨rfl,rfl⟩

end Frequency
end Kitaev
