module

public import Chiral.RibbonPure
public import Chiral.RibbonTransfer

/-!
# Spin matrix elements and vector norms on the three rays
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}
variable {u t : Ket d} {z : ℂ}

theorem act_sub (A B : Op d) (v : Ket d) : act (A-B) v = act A v - act B v := by
  rw [act,map_sub]; rfl

theorem act_neg (A : Op d) (v : Ket d) : act (-A) v = -act A v := by
  rw [act,map_neg]; rfl

theorem act_le (X : Op d) (v : Ket d) : ‖act X v‖ ≤ ‖X‖ * ‖v‖ :=
  (act X).le_opNorm _

theorem act_small (hx : ‖X‖ ≤ 1) (v : Ket d) : ‖act X v‖ ≤ ‖v‖ :=
  (act_le X v).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

theorem pure_inner (v : Ket d) (A : Op d) : mean (pure v) A = inner ℂ v (act A v) :=
  mean_pure v A

theorem pure_adjoint (v : Ket d) (X Y : Op d) :
    mean (pure v) (star X * Y) = inner ℂ (act X v) (act Y v) := by
  rw [pure_inner,act_mul,← act_adj]

theorem pure_expect (v : Ket d) (X : Op d) (hp : IsStarProjection P) :
    (mean (pure v) (star X * P * X)).re = ‖act P (act X v)‖^2 := by
  have h : star (P*X) * (P*X) = star X * P * X := by
    rw [star_mul,hp.isSelfAdjoint.star_eq,← mul_assoc,mul_assoc (star X) P P,hp.isIdempotentElem.eq]
  rw [← h,act_sq,act_mul]

theorem on_pure (hv : ‖v‖ = 1) (he : X * pure v = z • pure v) : act X v = z • v := by
  have hh := congrArg (fun A => act A v) he
  simpa only [act_mul,act_smul,self_pure hv] using hh

theorem fixes (hv : ‖v‖ = 1) (he : X * pure v = pure v) : act X v = v := by
  have hh := congrArg (fun A => act A v) he
  simpa only [act_mul,self_pure hv] using hh

omit [DecidableEq d] in
theorem in_band {F : Frame d} (hv : ‖v‖ = 1) (he : band F * pure v = pure v) :
    InBand F (pure v) := ⟨pure_state v hv,he⟩

end Ribbon
end Kitaev
