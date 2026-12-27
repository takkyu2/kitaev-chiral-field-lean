module

public import Chiral.HardVacuum

/-!
# Comparison of norm columns before and after a soft rotation followed by exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Real
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y V W J : Op d} {e : Bit} {I : Finset n}

variable {U R : Op d} {a b : ℝ}

theorem rotated_column (h : W ∈ unitary (Op d)) (X Y : Op d) :
    ‖dress W X * Y‖ = ‖X * (star W * Y)‖ := by
  rw [dress,mul_assoc,mul_assoc]
  exact CStarRing.norm_coe_unitary_mul ⟨_,h⟩ _

theorem comparison_column (hu : U ∈ unitary (Op d)) (hv : V ∈ unitary (Op d))
    (hw : W ∈ unitary (Op d)) (hr : ‖R‖ ≤ 1)
    (hx : ‖dress (V*U) X - dress W X‖ ≤ a*‖X‖) (he : ‖star U * R - R‖ ≤ b) :
    ‖X * R‖ ≤ ‖X * (star W * (V*R))‖ + (a+b)*‖X‖ := by
  have hh := (contract_right (show ‖V*R‖ ≤ 1 from
    (CStarRing.norm_coe_unitary_mul ⟨_,hv⟩ R).le.trans hr) _).trans hx
  rw [sub_mul] at hh
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add hh le_rfl)
  rw [rotated_column ((unitary _).mul_mem hv hu),rotated_column hw,star_mul,
    mul_assoc (star U),← mul_assoc (star V) V,hv.1,one_mul] at ht
  have hl := (norm_mul_le X _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [mul_sub,norm_sub_rev] at hl
  have hd := (norm_le_norm_sub_add _ _).trans (add_le_add hl ht)
  linarith only [hd]

variable {L : ℕ} [NeZero L] {p : Cell L} {s r w m k : ℕ}
variable {B F : Op (Pin L)} {C D : Pin L → Op d}

def transferCost (L : ℕ) [NeZero L] (p : Cell L) (r s m k : ℕ) (a b : ℝ) :=
  (pins p s).card * (4*shellLoss a m k) + 2*((pins p r).card*b)

def rotated (C D : Pin L → Op d) (B F : Op (Pin L)) (p : Cell L) (r : ℕ) (R : Op d) :=
  star (flow (rotor C D) (π/2)) * (flow (mix C D (softCore B F p r)) (π/2) * R)

theorem after_exchange [Nonempty d] (hc : Pair C D)
    (h : PolarTravel p r w a B) (q : PolarTravel p r w a F)
    (hv : soft F * soft B = soft B) (hl : s+8*m*w ≤ r)
    (hm : 60 ≤ m) (hk : k ≤ m) (hx : Piece C D (pins p s) 0 X)
    (hr : ‖R‖ ≤ 1) (hh : Faint C B p r R b) (hd : EmptyRows D B R) :
    ‖X*R‖ ≤ ‖X * rotated C D B F p r R‖ + transferCost L p r s m k a b * ‖X‖ := by
  have hp := (pad_proj p r).isSelfAdjoint.star_eq
  have h₁ := mix_star hc (hard_star h.herm hp) (hard_symm _ (pad_symm _ _))
  have h₂ := mix_star hc (blend_star (soft_star h.herm) (soft_star q.herm) hp)
    (blend_symm (soft_symm _) (soft_symm _) (pad_symm _ _))
  have ht : π/2 ≤ 2 := by linarith [pi_lt_four]
  apply comparison_column (flow_unit h₁ _) (flow_unit h₂ _) (flow_unit hc.skew _) hr
    (shell_mix hc h q hv hl (by rwa [abs_of_pos (by positivity : 0 < π/2)]) hm hk hx)
  exact (flow_small_star h₁ (by positivity) _).trans
    (mul_le_mul ht (hard_vacuum hc h.neg.src hh hd) (norm_nonneg _) (by norm_num))

end Shell
end Kitaev
