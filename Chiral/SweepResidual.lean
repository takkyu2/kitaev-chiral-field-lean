module

public import Chiral.SweepLeak
public import Chiral.ChartTranspose

/-!
# Leakage of a locally prepared high-frequency column into the undetected space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {S T B F D X : Op n}

theorem contract_left (h : ‖F‖ ≤ 1) (X : Op n) : ‖F*X‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _))

theorem contract_right (h : ‖F‖ ≤ 1) (X : Op n) : ‖X*F‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_one _))

theorem Enlarges.estimate (h : Enlarges S (test F D) B) (hf : star F = F)
    (hu : ‖F‖ ≤ 1) (hs : F*S = S) (hx : F*X = X) (hv : ‖X‖ ≤ 1) :
    ‖(1-B)*X‖ ≤ 2*(‖(1-D)*X‖ + ‖(1-D)*S‖) := by
  let Y := (1-S)*X
  have he : F*Y = Y := by rw [show Y = X - S*X by unfold Y; rw [sub_mul,one_mul],
    mul_sub,hx,← mul_assoc,hs]
  have ht : (1-test F D)*Y = F*((1-D)*Y) := by
    rw [test,dress,hf,sub_mul,one_mul,mul_assoc (F*D),he,sub_mul,one_mul,mul_sub,he,mul_assoc]
  apply (h.residual X).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ‖(1-test F D)*Y‖ ≤ _
  rw [ht]
  apply (contract_left hu _).trans
  rw [show Y = X - S*X by unfold Y; rw [sub_mul,one_mul],mul_sub,← mul_assoc (1-D) S]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (contract_right hv _))

variable {L : ℕ} [NeZero L] {p : Cell L} {x y κ t b : ℝ} {j r : ℕ}

theorem capture (g : Gauge L) (x y κ : ℝ) (ht : 0 < t)
    {V : Op (Pin L)} (hv : ‖V‖ ≤ 1) (he : modeFilter g x y κ t j * V = V)
    (hb : 0 ≤ b) (hk : ∀ k, k < j →
      ‖(1-pad p (radius r j))*modeFilter g x y κ t k*pad p (radius r k)‖ ≤ b)
    (hc : ‖(1-pad p (radius r j))*V‖ ≤ b) :
    ‖(1-chosen (modeFilter g x y κ t) (radius r) p j)*V‖ ≤ 4*3^j*b := by
  have ha := (cover_modes g x y κ r ht).tests.increase p j
  apply (ha.estimate (Chart.star_eval _ _) (Chart.norm_mask _ _) (earlier_modes g x y κ ht p r j)
    he hv).trans
  have hl := predecessor_leak g x y κ ht r hb hk
  have h₁ : b ≤ 3^j*b := le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num))
  linarith only [hc,hl,h₁]

end Shell
end Kitaev
