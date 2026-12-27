module

public import Chiral.RowParity
public import Chiral.NarrowEnergy

/-!
# Converting odd and even columns to two even columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {B : Op n} {X Y Z V P : Op d}
variable {R J T W : Op (Duplex d)} {s t a b u w : ℝ} {m : ℕ}

def upper (X : Op d) : Op (Duplex d) := left (plus X)

theorem upper_mul (X Y : Op d) : upper X * upper Y = upper (X*Y) := by
  rw [upper,upper,upper,← map_mul]
  simp [plus,fromBlocks_multiply]

theorem upper_add (X Y : Op d) : upper (X+Y) = upper X + upper Y := by
  rw [upper,upper,upper,← map_add]
  simp [plus,fromBlocks_add]

theorem upper_norm (X : Op d) : ‖upper X‖ ≤ ‖X‖ :=
  (NonUnitalStarAlgHom.norm_apply_le left (plus X)).trans_eq (norm_plus X)

theorem upper_proj (h : IsStarProjection P) : IsStarProjection (upper P) := by
  constructor
  · change upper P * upper P = _
    rw [upper_mul,h.isIdempotentElem.eq]
  change star (left (plus P)) = left (plus P)
  rw [← map_star,(plus_proj h).isSelfAdjoint.star_eq]

def topBlock (d : Type) [Fintype d] [DecidableEq d] := upper (1 : Op d)

theorem top_norm (d : Type) [Fintype d] [DecidableEq d] : ‖topBlock d‖ ≤ 1 :=
  proj_norm (upper_proj (IsStarProjection.one _))

omit [DecidableEq n] in
theorem odd_row (U : n → Op d) (B : Op n) (i : n) :
    row (copyC U) B i * topBlock d = (1-topBlock d) * row (copyC U) B i := by
  have he (j : n) : copyC U j * topBlock d = (1-topBlock d) * copyC U j := by
    rw [copyC,topBlock,upper,← map_mul,← map_one left,← map_sub,← map_mul]
    congr 1
    rw [sub_mul,one_mul,eq_sub_iff_add_eq]
    simp [gamma,plus,fromBlocks_multiply,fromBlocks_add]
  simp only [Majorana.row,Finset.sum_mul,Matrix.smul_mul,Finset.mul_sum,Matrix.mul_smul,he]

theorem by_parity (hv : Reflection J) (ho : J * topBlock d = (1-topBlock d)*J)
    (hc : ‖J*W-W*J‖ ≤ s) (hn : ‖R‖ ≤ 1) (he : ‖W*topBlock d*R‖ ≤ a)
    (hf : ‖W*topBlock d*(J*R)‖ ≤ b) :
    ‖W*R‖ ≤ a+b+s := by
  have hx : W*R = W*topBlock d*R + J*(W*topBlock d*(J*R)) -
      (J*W-W*J)*(topBlock d*(J*R)) := by
    have ht : J*topBlock d*J = 1-topBlock d := by rw [ho,mul_assoc,hv.sq,mul_one]
    rw [show W*R = W*topBlock d*R+ W*(1-topBlock d)*R by noncomm_ring,← ht]
    noncomm_ring
  have hk : ‖J*R‖ ≤ 1 := (CStarRing.norm_coe_unitary_mul ⟨_,hv.unit⟩ R).le.trans hn
  rw [hx]
  apply (norm_sub_le _ _).trans
  apply add_le_add ((norm_add_le _ _).trans (add_le_add he
    ((CStarRing.norm_coe_unitary_mul ⟨_,hv.unit⟩ _).le.trans hf)))
  exact (contract_right ((contract_left (top_norm _) _).trans hk) _).trans hc

end Shell
end Kitaev
