module

public import Chiral.RealEnergy

/-!
# An exact low-energy equation with an uncompressed remainder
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

section Eliminate
variable {d : Type} [Fintype d] [DecidableEq d] {P A V R Y : Op d}

def second (P R V W : Op d) := P * V * R * W * P

def cubic (P R U V W : Op d) := P * U * R * V * R * W * P

def remainder (P R V : Op d) := P * V * R * V * R * V * R * V

theorem eliminate (hc : Commute A P) (hi : R * A = 1-P)
    (hv : P * V * P = 0) (hy : A * Y = -(V * Y)) :
    Y = P * Y - R * V * Y ∧
    A * P * Y = (second P R V V - cubic P R V V V) * Y + remainder P R V * Y := by
  have he : Y = P * Y - R * V * Y := by
    have hu := congrArg (R * ·) hy
    rw [← mul_assoc,hi,sub_mul,one_mul,mul_neg,← mul_assoc] at hu
    exact sub_eq_iff_eq_add'.mp hu
  refine ⟨he,?_⟩
  have hu (B : Op d) : B * Y = B * P * Y - B * R * V * Y := by
    conv_lhs => rhs; rw [he]
    rw [mul_sub,← mul_assoc,← mul_assoc,← mul_assoc]
  rw [hc.eq,mul_assoc,hy,mul_neg,← mul_assoc,hu (P*V),hv,zero_mul,zero_sub,neg_neg,
    hu (P*V*R*V),hu (P*V*R*V*R*V),sub_sub_eq_add_sub,second,cubic,remainder,sub_mul]
  abel

theorem remainder_le (hp : IsStarProjection P) (hr : ‖R‖ ≤ 400000) (V : Op d) :
    ‖remainder P R V‖ ≤ 400000^3 * ‖V‖^4 := by
  have ht : ∀ {A B : Op d} {a b : ℝ}, ‖A‖ ≤ a → ‖B‖ ≤ b → ‖A*B‖ ≤ a*b :=
    fun ha hb => (norm_mul_le _ _).trans
      (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have hv : ‖V‖ ≤ ‖V‖ := le_rfl
  exact (ht (ht (ht (ht (ht (ht (ht (proj_norm hp) hv) hr) hv) hr) hv) hr) hv).trans
    (le_of_eq (by ring))

end Eliminate

theorem exact_elimination (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ E (total L x y J h κ) 3)
    {Y : Obs L} (hY : total L x y J h κ * Y = e • Y) :
    let R := ray L x y κ e
    let V := perturb L J h
    Y = flat L * Y - R * V * Y ∧
    offsetH L x y κ e * flat L * Y =
      (second (flat L) R V V - cubic (flat L) R V V V) * Y + remainder (flat L) R V * Y ∧
    ‖remainder (flat L) R V‖ ≤ 400000^3 * ‖V‖^4 := by
  have ht := threshold hL hl hx hy hm he
  have hu : offsetH L x y κ e * Y = -(perturb L J h * Y) := by
    rw [total,add_mul] at hY
    rw [offsetH,sub_mul,Matrix.smul_mul,one_mul,← hY]
    abel
  have hv := eliminate off_comm (ray_right hL hl hx hy hm ht) (flat_kill hl J h) hu
  exact ⟨hv.1,hv.2,remainder_le (flat_proj _) (ray_norm hL hl hx hy hm ht) _⟩

end Coupled
end Kitaev
