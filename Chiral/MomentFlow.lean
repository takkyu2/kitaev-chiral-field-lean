module

public import Chiral.MomentProduct

/-!
# Controlling the full unitary evolution by repeated commutators on a vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths NormedSpace
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H K X Y R Z : Op d} {a b t w : ℝ} {n i : ℕ}

theorem spin_deriv (hk : star K = -K) (X R : Op d) (u : ℝ) :
    HasDerivAt (fun s => star (flow K s) * (X * (flow K s * R)))
      (star (flow K u) * (deltaOp X K * (flow K u * R))) u := by
  have he := hasDerivAt_exp_smul_const' K u
  convert he.star.mul ((he.mul_const R).const_mul X) using 1 <;> try rfl
  dsimp [deltaOp,flow]
  rw [star_mul,hk]
  noncomm_ring

theorem from_vacuum (hk : star K = -K) (ht : 0 ≤ t) (hr : X*R = 0)
    (hh : ∀ s ∈ Set.Icc 0 t, ‖deltaOp X K * (flow K s * R)‖ ≤ a) :
    ‖X * (flow K t * R)‖ ≤ a*t := by
  have he (u : ℝ) (B : Op d) : ‖star (flow K u) * B‖ = ‖B‖ :=
    CStarRing.norm_coe_unitary_mul (star (⟨_,flow_unit hk u⟩ : unitary _)) _
  have hv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => star (flow K s) * (X * (flow K s * R))) (a := 0) (b := t)
    (f' := fun s => star (flow K s) * (deltaOp X K * (flow K s * R)))
    (fun s _ => (spin_deriv hk X R s).hasDerivWithinAt)
    (fun s hs => (he s _).le.trans (hh s ⟨hs.1,hs.2.le⟩)) _ (Set.right_mem_Icc.mpr ht)
  rwa [flow_zero,one_mul,hr,mul_zero,sub_zero,he,sub_zero] at hv

def momentFactor : ℕ → ℝ
  | 0 => 1
  | m+1 => 2^(m+1)*momentFactor m*2

theorem moment_pos (n : ℕ) : 0 < momentFactor n := by
  induction n <;> rw [momentFactor] <;> positivity

theorem moment_step (n : ℕ) : momentFactor n ≤ momentFactor (n+1) := by
  rw [momentFactor]
  have hu := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n+1))
    (moment_pos n).le
  linarith [moment_pos n]

theorem vacuum_moments (hk : star K = -K) (hw : 0 ≤ w) (h : Jets H (deltaOp H K) w w)
    (hr : H*R = 0) (hb : ‖R‖ ≤ 1) (n : ℕ) (ht : 0 ≤ t) (hu : t ≤ 2) :
    Moments H (flow K t*R) n (momentFactor n) w := by
  induction n generalizing t with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,pow_zero,one_mul,pow_zero,mul_one,momentFactor]
    exact (CStarRing.norm_coe_unitary_mul ⟨_,flow_unit hk _⟩ R).le.trans hb
  | succ n ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · have hh : H^(n+1)*R = 0 := by rw [pow_succ,mul_assoc,hr,mul_zero]
      have h₁ := from_vacuum hk ht hh (fun s hs => comm_moment h hw
        (ih hs.1 (hs.2.trans hu)))
      refine h₁.trans ((mul_le_mul_of_nonneg_left hu (by have := moment_pos n; positivity)).trans_eq ?_)
      rw [momentFactor]
      ring
    exact (ih ht hu _ (Nat.le_of_lt_succ hl)).trans
      (mul_le_mul_of_nonneg_right (moment_step _) (by positivity))

end Shell
end Kitaev
