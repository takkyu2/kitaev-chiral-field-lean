module

public import Chiral.Taylor

/-!
# Microscopic conjugation with the fourth-order integrals retained
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

open NormedSpace
variable {L : ℕ} [NeZero L] {x y κ e : ℝ} {B : Frame (Space L)} {P : Obs L}

theorem spin_conjugation (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L)
    (hb : Diagonalizes (exactH L x y κ) B) (hp : IsStarProjection P)
    (hy' : exactH L x y κ * P = e • P) (J : ℝ) (h : Triple)
    {g : ℝ} (hg : 0 < g) (hle : g ≤ barrier) :
    let A := exactH L x y κ
    let R := ray L x y κ e
    let V := perturb L J h
    let U := generator A B g V
    let D := channel A B g V
    exp U ∈ unitary (Obs L) ∧ D*P = 0 ∧ P*D = 0 ∧
    star (exp U) * total L x y J h κ * exp U =
      A + D + y₂ V D U + y₃ V D U + fourth A V U ∧
    P * (star (exp U) * total L x y J h κ * exp U) * P =
      e • P - second P R V V + cubic P R V V V + P * fourth A V U * P ∧
    ‖P * fourth A V U * P‖ ≤ ‖b₄ A U‖/24 + ‖b₃ V U‖/6 := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  let A := exactH L x y κ
  let V := perturb L J h
  let U := generator A B g V
  let D := channel A B g V
  have ha : A.IsHermitian := spinH_hermitian hs _ _ _ _
  have hv := perturb_herm hs J h
  have hu : star U = -U := generator_skew A B g hv
  have hw : exp U ∈ unitary (Obs L) := by simpa only [one_smul] using exp_unit hu 1
  have ht : star (exp U) * total L x y J h κ * exp U =
      A + D + y₂ V D U + y₃ V D U + fourth A V U := by
    have he := expand_exact (commutator_equation ha hb g V)
    rwa [flow_dress hu,dress,star_star,one_smul] at he
  obtain ⟨h₁,h₂,-,-,h₃,h₄⟩ :=
    microscopic_coefficients hL hl hx hy hm he hb hp hy' hv (flat_kill hl J h) hg hle
  refine ⟨hw,h₁,h₂,ht,?_,(Swap.compress_norm hp _).trans (fourth_le hu _ _)⟩
  rw [ht,mul_add,add_mul,mul_add,add_mul,mul_add,add_mul,mul_add,add_mul,
    show P * D = 0 from h₂,zero_mul,add_zero,mul_assoc P A P,show A*P = e • P from hy',
    Matrix.mul_smul,hp.isIdempotentElem.eq,h₃,h₄,sub_eq_add_neg]

end Frequency
end Kitaev
