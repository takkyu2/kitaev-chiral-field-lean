module

public import Chiral.Model

/-!
# Restriction of a sector inverse to any invariant subspace of columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

/-- The subspace is a space of matrices with a free right index. -/
def Preserves (M : Submodule ℂ (Op d)) (A : Op d) : Prop :=
  ∀ ⦃X⦄, X ∈ M → A * X ∈ M

theorem Preserves.one (M : Submodule ℂ (Op d)) : Preserves M 1 :=
  fun X h => by rwa [one_mul]

omit [DecidableEq d] in
theorem Preserves.add (ha : Preserves M A) (hb : Preserves M B) : Preserves M (A+B) :=
  fun _ h => by rw [add_mul]; exact M.add_mem (ha h) (hb h)

omit [DecidableEq d] in
theorem Preserves.sub (ha : Preserves M A) (hb : Preserves M B) : Preserves M (A-B) :=
  fun _ h => by rw [sub_mul]; exact M.sub_mem (ha h) (hb h)

omit [DecidableEq d] in
theorem Preserves.mul (ha : Preserves M A) (hb : Preserves M B) : Preserves M (A*B) :=
  fun _ h => by rw [mul_assoc]; exact ha (hb h)

omit [DecidableEq d] in
theorem Preserves.scale (ha : Preserves M A) (c : ℂ) : Preserves M (c • A) :=
  fun _ h => by rw [Matrix.smul_mul]; exact M.smul_mem _ (ha h)

omit [DecidableEq d] in
theorem Preserves.real (ha : Preserves M A) (c : ℝ) : Preserves M (c • A) := by
  rw [← Complex.coe_smul]
  exact ha.scale _

/-- Injectivity of the restriction suffices. No spectral condition on the omitted sector. -/
theorem Preserves.inverse (ha : Preserves M A) (hl : B*A = 1) : Preserves M B := by
  let f : M →ₗ[ℂ] M := (LinearMap.mulLeft ℂ A).restrict (fun _ h => ha h)
  have hl' (x : M) : B * (f x).val = x.val := by
    change B * (A * x.val) = _
    rw [← mul_assoc,hl,one_mul]
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (by rw [← hl' x,h,hl'])
  intro X hX
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi ⟨X,hX⟩
  rw [show B*X = x.val by simpa only [hx] using hl' x]
  exact x.property

theorem Preserves.sector (hh : Preserves M H) (hp : Preserves M P)
    (hpp : P*P = P) (hj : J*H = P) (hjp : J*P = J) (hc : P*H = H*P) :
    Preserves M J := by
  have he : (J+(1-P))*(H*P+(1-P)) = 1 := by
    have hz : (1-P)*(H*P) = 0 := by
      rw [sub_mul,one_mul,← mul_assoc,hc,mul_assoc,hpp,sub_self]
    rw [add_mul,mul_add (1-P),hz,zero_add,mul_add J,← mul_assoc,hj,hpp,mul_sub,mul_one,hjp,
      sub_self,add_zero,sub_mul,one_mul,mul_sub,mul_one,hpp,sub_self,sub_zero]
    abel
  have ho := (Preserves.one M).sub hp
  have hv := (((hh.mul hp).add ho).inverse he).sub ho
  rwa [add_sub_cancel_right] at hv

end Defect.Spokes
end Kitaev
