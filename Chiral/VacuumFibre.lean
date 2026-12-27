module

public import Chiral.Expectation
public import Chiral.FiniteGrad

/-!
# Exact scalar endpoint of a full rotation in a single flux sector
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

structure Fibre (C : n → Op d) (J Z F : Op d) : Prop where
  gen : Graded C J
  proj : IsStarProjection Z
  atom : Atom F
  central : ∀ i, Commute Z (C i)
  parity : Commute Z J
  positive : J * F = F
  sector : Z * F = F
  vac : ∃ B : Op n, Polar B ∧ form C B * F = 0 ∧
    ∀ V, Z * V = V → form C B * V = 0 → F * V = V

def first (C : n → Op d) (i : n) := left (C i)
def second (C : n → Op d) (J : Op d) (i : n) := J ⊗ₖ C i
def turn (C : n → Op d) (J : Op d) := flow (rotor (first C) (second C J)) (Real.pi/2)

theorem Fibre.pair (h : Fibre C J Z F) : Pair (first C) (second C J) := h.gen.tensor

theorem Fibre.right_grade (h : Fibre C J Z F) : F * J = F := by
  have he := congrArg star h.positive
  rwa [star_mul,h.atom.proj.isSelfAdjoint.star_eq,h.gen.refl.herm.star_eq] at he

theorem Fibre.odd (h : Fibre C J Z F) (hx : Cross J X 1) : mean F X = 0 := by
  have hc := congrArg (fun Y => F * Y * F) (cross_one.mp hx)
  simp only [← mul_assoc,h.right_grade,mul_neg,neg_mul] at hc
  rw [mul_assoc _ J,h.positive,h.atom.compress] at hc
  have hz : (2:ℂ) • (mean F X • F) = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg]; exact hc
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_right h.atom.ne

theorem Fibre.swapped (h : Fibre C J Z F) :
    left F * (star (turn C J) * (Z ⊗ₖ F)) = star (turn C J) * (Z ⊗ₖ F) := by
  obtain ⟨A,hp,hk,hs⟩ := h.vac
  have hd : EmptyRows (second C J) A (Z ⊗ₖ F) := by
    rw [empty_iff hp,show form (second C J) A = right (form C A) from form_right _ h.gen.refl _,
      right_app,← mul_kronecker_mul,hk,kronecker_zero]
  have he := h.pair.exchange hd
  rw [empty_iff hp,show form (first C) A = left (form C A) from form_left _ _] at he
  refine tensor_support hs _ (h.pair.sector ?_ (fun i => (h.central i).map left)
    (fun i => (tensor_comm h.parity.symm (C i)).symm) _) he
  rw [left_app,← mul_kronecker_mul,h.proj.isIdempotentElem.eq,one_mul]

theorem rotate_end {A P : Op d} (hw : X ∈ unitary _) (hr : IsStarProjection R)
    (hp : P.IsHermitian) (hv : P * (star X * R) = star X * R)
    {z : ℂ} (ha : P*A*P = z • P) : R * dress X A * R = z • R := by
  have he := congrArg star hv
  rw [star_mul,star_mul,hr.isSelfAdjoint.star_eq,star_star,hp.star_eq] at he
  calc
    _ = R * X * (P * A * P) * (star X * R) := by
      rw [← mul_assoc (R*X) (P*A),← mul_assoc (R*X) P,he,mul_assoc _ P,hv,dress]
      simp only [mul_assoc]
    _ = _ := by
      rw [ha,Matrix.mul_smul,Matrix.smul_mul,he,← mul_assoc, mul_assoc R X,hw.2,
        mul_one,hr.isIdempotentElem.eq]

theorem Fibre.endpoint (h : Fibre C J Z F) (X : Op d) :
    Z * channel F (turn C J) X * Z = mean F X • Z := by
  have hp : IsStarProjection (Z ⊗ₖ F) :=
    ⟨by rw [IsIdempotentElem,← mul_kronecker_mul,h.proj.isIdempotentElem.eq,h.atom.proj.isIdempotentElem.eq],
     by rw [IsSelfAdjoint,star_eq_conjTranspose,conjTranspose_kronecker,← star_eq_conjTranspose,
      ← star_eq_conjTranspose,h.proj.isSelfAdjoint.star_eq,h.atom.proj.isSelfAdjoint.star_eq]⟩
  apply corner_injective h.atom.proj h.atom.ne
  change (Z * channel F (turn C J) X * Z) ⊗ₖ F = (mean F X • Z) ⊗ₖ F
  rw [channel_eq,sandwich h.atom,smul_kronecker]
  exact rotate_end (flow_unit h.pair.skew _) hp
    (by rw [IsHermitian,← star_eq_conjTranspose,← map_star,h.atom.proj.isSelfAdjoint.star_eq])
    h.swapped (by rw [← map_mul,← map_mul,h.atom.compress,map_smul])

end Soft
end Kitaev
