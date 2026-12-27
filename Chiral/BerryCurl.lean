module

public import Chiral.BerryMap

/-!
# The projector curvature is the exterior derivative in either chart
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real
open scoped MatrixOrder

namespace MapData
variable (q : MapData)

theorem tangent (v p : Coord) :
    (1-2*q.a p)*D v q.a p = 2*(q.c p*D v q.c p + q.d p*D v q.d p) := by
  have he : q.a * (1-q.a) = q.c * q.c + q.d * q.d := funext q.sphere
  have h := congrArg (fun g => D v g p) he
  have h₁ : DifferentiableAt ℝ (1 : Scalar) p := differentiableAt_const 1
  rw [D_mul (q.diff_a p) (h₁.sub (q.diff_a p)),D_sub h₁ (q.diff_a p),D_one,
    D_add ((q.diff_c p).mul (q.diff_c p)) ((q.diff_d p).mul (q.diff_d p)),
    D_mul (q.diff_c p) (q.diff_c p),D_mul (q.diff_d p) (q.diff_d p),
    Pi.sub_apply,Pi.one_apply] at h
  linarith only [h]

theorem relation (p : Coord) :
    (1-2*q.a p)*q.R p = 2*(q.a p*(1-q.a p))*q.J p := by
  rw [q.sphere]
  simp only [R,J,W_def]
  linear_combination
    (q.c p*D e₂ q.d p-q.d p*D e₂ q.c p)*q.tangent e₁ p -
    (q.c p*D e₁ q.d p-q.d p*D e₁ q.c p)*q.tangent e₂ p

theorem DW (u v p : Coord) :
    D u (q.W v) p =
      q.c p*D u (D v q.d) p + D v q.d p*D u q.c p -
        (q.d p*D u (D v q.c) p + D v q.c p*D u q.d p) := by
  have h₁ := (D_smooth q.hc v).differentiable one_ne_zero p
  have h₂ := (D_smooth q.hd v).differentiable one_ne_zero p
  rw [W,D_sub ((q.diff_c p).mul h₂) ((q.diff_d p).mul h₁),
    D_mul (q.diff_c p) h₂,D_mul (q.diff_d p) h₁]

theorem dW (p : Coord) : D e₁ (q.W e₂) p - D e₂ (q.W e₁) p = 2*q.J p := by
  rw [q.DW,q.DW,D_swap q.hd p e₁ e₂,D_swap q.hc p e₁ e₂,J]
  ring

theorem DA {p : Coord} (h : q.a p ≠ 0) (u v : Coord) :
    D u (q.A v) p =
      (D u (q.W v) p * q.a p - q.W v p * D u q.a p) / (q.a p)^2 :=
  D_div ((q.W_smooth v).differentiable one_ne_zero p) (q.diff_a p) h

theorem curl {p : Coord} (h : q.a p ≠ 0) :
    q.F p = D e₁ (q.A e₂) p - D e₂ (q.A e₁) p := by
  rw [q.DA h,q.DA h,← sub_div,eq_div_iff (pow_ne_zero _ h)]
  have hr := q.relation p
  unfold F R at *
  linear_combination (1+2*q.a p)*hr - q.a p*q.dW p

theorem integral {l r : ℝ} (hlr : l ≤ r) (h : ∀ p ∈ closedRect l r, q.a p ≠ 0) :
    areaInt q.F l r = edgeInt (q.A e₂) r - edgeInt (q.A e₂) l :=
  cylinder hlr (fun p hp => q.A_smooth (h p hp) e₁)
    (fun p hp => q.A_smooth (h p hp) e₂) q.A₁_period (fun p hp => q.curl (h p hp))

end MapData

end Berry
end Kitaev
