module

public import Chiral.PureSlice

/-!
# Compression by a stationary second vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

def channel (F : Op d) (W : Op (d × d)) : Op d →ₗ[ℂ] Op d where
  toFun X := slice F (dress W (left X))
  map_add' X Y := by rw [map_add,dress_add,map_add]
  map_smul' z X := by rw [map_smul,dress_smul,map_smul,RingHom.id_apply]

theorem channel_eq (F : Op d) (W : Op (d × d)) (X : Op d) :
    channel F W X = slice F (dress W (left X)) := rfl

theorem channel_norm (h : Atom F) (hw : W ∈ unitary _) (X : Op d) : ‖channel F W X‖ ≤ ‖X‖ := by
  rw [channel_eq]
  apply (slice_norm h _).trans
  rw [norm_dress hw]
  exact NonUnitalStarAlgHom.norm_apply_le left _

theorem channel_star (h : Atom F) (W : Op (d × d)) (X : Op d) :
    channel F W (star X) = star (channel F W X) := by
  rw [channel_eq,channel_eq,map_star left,← Matter.dress_star,slice_star h]

theorem sandwich (h : Atom F) (R S : Op d) (V : Op (d × d)) :
    (R * slice F V * S) ⊗ₖ F = (R ⊗ₖ F) * V * (S ⊗ₖ F) := by
  have he (A : Op d) : right F * left A = A ⊗ₖ F := by
    rw [right_app,left_app,← mul_kronecker_mul,one_mul,mul_one]
  have he' (A : Op d) : left A * right F = A ⊗ₖ F := by
    rw [right_app,left_app,← mul_kronecker_mul,mul_one,one_mul]
  rw [← bimodule h,slice_corner h,← mul_assoc,← mul_assoc,he]
  simp only [mul_assoc,he']

theorem stationary (h : Atom F) (hr : R.IsHermitian)
    (hv : star W * (R ⊗ₖ F) = R ⊗ₖ F) (X : Op d) :
    R * channel F W X * R = R * X * R := by
  have ha : star (R ⊗ₖ F) = R ⊗ₖ F := by
    rw [star_eq_conjTranspose,conjTranspose_kronecker,hr.eq,← star_eq_conjTranspose,
      h.proj.isSelfAdjoint.star_eq]
  have he := congrArg star hv
  rw [star_mul,ha,star_star] at he
  apply corner_injective h.proj h.ne
  change (R * channel F W X * R) ⊗ₖ F = (R * X * R) ⊗ₖ F
  rw [channel_eq,sandwich h,dress,← mul_assoc,← mul_assoc,he,mul_assoc _ (star W),hv,
    ← sandwich h,slice_left h]

theorem channel_mean (h : Atom F) (hv : star W * (F ⊗ₖ F) = F ⊗ₖ F) (X : Op d) :
    mean F (channel F W X) = mean F X := by
  have he := stationary h h.proj.isSelfAdjoint hv X
  rw [h.compress,h.compress] at he
  exact smul_left_injective ℂ h.ne he

theorem channel_module (h : Atom F) (hl : Commute (left Z) W)
    (hr : Commute (left Z) (star W)) (X : Op d) :
    channel F W (Z * X * Z) = Z * channel F W X * Z := by
  rw [channel_eq,channel_eq,← bimodule h,map_mul,map_mul,dress,dress,← mul_assoc,
    ← mul_assoc,← hl.eq]
  simp only [mul_assoc,hr.eq]

theorem slice_mul (h : Atom F) (X : Op d) (V : Op (d × d)) :
    slice F (left X * V) = X * slice F V := by simpa using bimodule h X 1 V

theorem mul_slice (h : Atom F) (X : Op d) (V : Op (d × d)) :
    slice F (V * left X) = slice F V * X := by simpa using bimodule h 1 X V

end Soft
end Kitaev
