module

public import Chiral.HardVacuum

/-!
# Energy moments of operators with bounded repeated commutators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H K X Y R Z : Op d} {a b t w : ℝ} {n i : ℕ}

def deltaOp (H X : Op d) := H*X - X*H

def jet (H X : Op d) : ℕ → Op d
  | 0 => X
  | j+1 => deltaOp H (jet H X j)

def Jets (H X : Op d) (a w : ℝ) := ∀ i, ‖jet H X i‖ ≤ a*w^i

def Moments (H Z : Op d) (n : ℕ) (b w : ℝ) :=
  ∀ i ≤ n, ‖H^i * Z‖ ≤ b*w^i

theorem Moments.shorten (h : Moments H Z (n+1) b w) :
    Moments H Z n b w := fun _ hi => h _ (Nat.le_succ_of_le hi)

theorem Moments.shift (h : Moments H Z (n+1) b w) :
    Moments H (H*Z) n (b*w) w := by
  intro i hi
  rw [← mul_assoc,← pow_succ,mul_assoc b,mul_comm w,← pow_succ]
  exact h _ (Nat.succ_le_succ hi)

theorem Moments.first (h : Moments H Z n b w) : ‖Z‖ ≤ b := by
  simpa using h 0 (Nat.zero_le _)

theorem Jets.product (h : Jets H X a w) (hz : Moments H Z n b w) (i : ℕ) :
    ‖H^n * (jet H X i * Z)‖ ≤ 2^n * (a*w^i) * (b*w^n) := by
  induction n generalizing Z b i with
  | zero =>
    rw [pow_zero,one_mul,pow_zero,one_mul,pow_zero,mul_one]
    exact (norm_mul_le _ _).trans (mul_le_mul (h i) hz.first (norm_nonneg _)
      ((norm_nonneg _).trans (h i)))
  | succ n ih =>
    have he : H*(jet H X i * Z) = jet H X (i+1)*Z + jet H X i * (H*Z) := by
      rw [jet,deltaOp,sub_mul,mul_assoc,mul_assoc,sub_add_cancel]
    rw [pow_succ,mul_assoc,he,mul_add]
    apply (norm_add_le _ _).trans
    exact (add_le_add (ih hz.shorten (i+1)) (ih hz.shift i)).trans_eq (by ring)

theorem Jets.act (h : Jets H X a w) (hz : Moments H Z n b w) :
    ‖H^n * (X*Z)‖ ≤ 2^n * a * (b*w^n) := by
  simpa [jet] using h.product hz 0

theorem comm_moment (h : Jets H (deltaOp H K) w w) (hw : 0 ≤ w)
    (hz : Moments H Z n b w) :
    ‖deltaOp (H^(n+1)) K * Z‖ ≤ 2^(n+1)*b*w^(n+1) := by
  induction n generalizing Z b with
  | zero =>
    have hu := h.act hz
    have hb := (norm_nonneg _).trans hz.first
    rw [pow_one,pow_one,pow_one]
    exact (by simpa using hu : ‖deltaOp H K * Z‖ ≤ w*b).trans (by nlinarith)
  | succ n ih =>
    have he : deltaOp (H^(n+1+1)) K * Z =
        H^(n+1)*(deltaOp H K * Z) + deltaOp (H^(n+1)) K * (H*Z) := by
      rw [pow_succ _ (n+1)]
      unfold deltaOp
      noncomm_ring
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add (h.act hz) (ih hz.shift)).trans_eq (by ring))

end Shell
end Kitaev
