module

public import Chiral.Exchange

/-!
# Two anticommuting copies on a tensor product
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open Majorana
open scoped MatrixOrder Kronecker

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

def left : Op d →⋆ₐ[ℂ] Op (d × d) where
  toFun X := X ⊗ₖ (1 : Op d)
  map_one' := one_kronecker_one
  map_zero' := zero_kronecker _
  map_mul' X Y := by rw [← mul_kronecker_mul,one_mul]
  map_add' X Y := add_kronecker _ _ _
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_kronecker,one_kronecker_one]
  map_star' X := by rw [star_eq_conjTranspose,star_eq_conjTranspose,
    conjTranspose_kronecker,conjTranspose_one]

def right : Op d →⋆ₐ[ℂ] Op (d × d) where
  toFun X := (1 : Op d) ⊗ₖ X
  map_one' := one_kronecker_one
  map_zero' := kronecker_zero _
  map_mul' X Y := by rw [← mul_kronecker_mul,one_mul]
  map_add' X Y := kronecker_add _ _ _
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    kronecker_smul,one_kronecker_one]
  map_star' X := by rw [star_eq_conjTranspose,star_eq_conjTranspose,
    conjTranspose_kronecker,conjTranspose_one]

theorem left_app (X : Op d) : left X = X ⊗ₖ (1 : Op d) := rfl
theorem right_app (X : Op d) : right X = (1 : Op d) ⊗ₖ X := rfl

def entryBlock (b c : d) (V : Op (d × d)) : Op d := of fun i j => V (i,b) (j,c)

theorem entry_mul (A : Op d) (V : Op (d × d)) (b c : d) :
    entryBlock b c (left A * V) = A * entryBlock b c V := by
  ext i j
  simp [left_app,entryBlock,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [Fintype d] [DecidableEq d] in
theorem entry_ext {V W : Op (d × d)}
    (h : ∀ b c, entryBlock b c V = entryBlock b c W) : V = W := by
  ext ⟨i,b⟩ ⟨j,c⟩
  exact congrFun (congrFun (h b c) i) j

theorem tensor_support {Z A F : Op d}
    (hs : ∀ V, Z * V = V → A * V = 0 → F * V = V)
    (V : Op (d × d)) (hz : left Z * V = V) (ha : left A * V = 0) : left F * V = V := by
  apply entry_ext
  intro b c
  rw [entry_mul]
  apply hs
  · rw [← entry_mul,hz]
  rw [← entry_mul,ha]
  rfl

theorem tensor_comm {A B : Op d} (h : Commute A B) (Y : Op d) :
    Commute (A ⊗ₖ Y) (left B) := by
  rw [Commute,SemiconjBy,left_app,← mul_kronecker_mul,← mul_kronecker_mul,
    mul_one,one_mul,h.eq]

omit [DecidableEq d] in
theorem tensor_state {A B : Op d} (h : State A) (k : State B) :
    State (A ⊗ₖ B) :=
  ⟨h.1.kronecker k.1,by rw [trace_kronecker,h.2,k.2,one_mul]⟩

theorem tensor_mean (A : Op d) {B : Op d} (h : State B) (X : Op d) :
    mean (A ⊗ₖ B) (left X) = mean A X := by
  rw [mean,mean,left_app,← mul_kronecker_mul,mul_one,trace_kronecker,h.2,mul_one]

structure Graded (C : n → Op d) (J : Op d) : Prop where
  gen : ∀ i, Reflection (C i)
  skew : ∀ i j, i ≠ j → C i * C j = -(C j * C i)
  refl : Reflection J
  neg : ∀ i, C i * J = -(J * C i)

variable {C : n → Op d} {X J R S F Z : Op d} {P Q : Op n} {ε : ℝ} {α : ℂ}

omit [Fintype n] [DecidableEq n] in
theorem Graded.tensor (h : Graded C J) :
    Pair (fun i => left (C i)) (fun i => J ⊗ₖ C i) where
  left i := ⟨by rw [IsHermitian,← star_eq_conjTranspose,← map_star,(h.gen i).herm.star_eq],
    by rw [← map_mul,(h.gen i).sq,map_one]⟩
  right i := ⟨by rw [IsHermitian,conjTranspose_kronecker,h.refl.herm.eq,(h.gen i).herm.eq],
    by rw [← mul_kronecker_mul,h.refl.sq,(h.gen i).sq,one_kronecker_one]⟩
  first i j hij := by rw [← map_mul,← map_mul,h.skew i j hij,map_neg]
  second i j hij := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,h.refl.sq,h.skew i j hij,
      ← right_app,← right_app,map_neg]
  cross i j := by
    rw [left_app,← mul_kronecker_mul,← mul_kronecker_mul,h.neg,one_mul,mul_one]
    ext
    simp

omit [DecidableEq n] in
theorem form_left (C : n → Op d) (P : Op n) :
    form (fun i => left (C i)) P = left (form C P) := by
  simp only [form_eq,map_smul,map_sum,map_mul,map_star]

omit [DecidableEq n] in
theorem form_right (C : n → Op d) (h : Reflection J) (P : Op n) :
    form (fun i => J ⊗ₖ C i) P = right (form C P) := by
  simp only [form_eq,map_smul,map_sum,right_app,star_eq_conjTranspose,
    conjTranspose_kronecker,← mul_kronecker_mul,h.herm.eq,h.sq]

theorem Graded.local_bound (h : Graded C J) (hx : Commute J X)
    (hp : Polar P) (hq : Polar Q) (hr : State R) (ht : State S)
    (hc : form C P * R = 0) (hd : form C Q * S = 0) (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) (hz : Z * R = R) (hzc : ∀ i, Commute Z (C i)) (hzj : Commute Z J)
    (hf : F.IsHermitian) (hs : ∀ V, Z * V = V → form C Q * V = 0 → F * V = V)
    (hu : F * X * F = α • F) :
    ‖α - mean R X‖ ≤ 4 * (Fintype.card n:ℝ)^2 * ε * ‖X‖ := by
  rw [← tensor_mean R ht X]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (NonUnitalStarAlgHom.norm_apply_le left X) (by positivity))
  refine h.tensor.local_bound (fun j => tensor_comm hx (C j)) hp hq (tensor_state hr ht)
    ?_ ?_ ?_ he' (Z := left Z) ?_ (fun i => (hzc i).map left)
    (fun i => (tensor_comm hzj.symm (C i)).symm) (F := left F) ?_ ?_ ?_
  · rw [empty_iff hp,form_left,left_app,← mul_kronecker_mul,hc,zero_kronecker]
  · rw [empty_iff hq,form_right _ h.refl,right_app,← mul_kronecker_mul,hd,kronecker_zero]
  · exact fun i j hi hj => he i j (fun u => hi (u.map left)) (fun u => hj (u.map left))
  · rw [left_app,← mul_kronecker_mul,hz,one_mul]
  · rw [IsHermitian,← star_eq_conjTranspose,← map_star,hf.star_eq]
  · intro V hv hk
    rw [empty_iff hq,form_left] at hk
    exact tensor_support hs V hv hk
  rw [← map_mul,← map_mul,hu,map_smul]

end Swap
end Kitaev
