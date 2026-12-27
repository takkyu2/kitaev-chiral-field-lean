module

public import Chiral.SmoothCut

/-!
# Removing the first order response in a fixed window through zero chirality
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

section General
variable {d : Type} [Fintype d] [DecidableEq d]
variable {A U V X Y P : Op d} {B : Frame d} {s t : ℝ}

theorem cut_kills (ha : A.IsHermitian) (hb : Diagonalizes A B)
    {g : ℝ} (hg : 0 < g) (hy : A * Y = t • Y)
    (hv : ∀ (X : Op d) (s : ℝ), X * A = s • X → s ≤ t+g → X * V * Y = 0) :
    channel A B g V * Y = 0 := by
  have hu (i) : pure (B i) * channel A B g V * Y = 0 := by
    rw [channel,sandwich ha hb (block_r ha hb i) hy]
    by_cases he : val A i ≤ t+g
    · rw [hv _ _ (block_r ha hb i) he,smul_zero]
    rw [low_zero hg (by linarith only [he,le_abs_self (val A i - t)] :
      g ≤ |val A i-t|),zero_smul]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hu i)
  rwa [← Finset.sum_mul,← Finset.sum_mul,sum_pure,one_mul,Finset.sum_const_zero] at he

theorem act_flat (ha : A.IsHermitian) (hb : Diagonalizes A B) (hc : Commute A P)
    (hv : P * V * P = 0) (f : ℝ → ℝ) : P * act A B f V * P = 0 := by
  apply by_blocks B
  intro i j
  have hx : pure (B i) * P * A = val A i • (pure (B i)*P) := by
    rw [mul_assoc,hc.symm.eq,← mul_assoc,block_r ha hb,Matrix.smul_mul]
  have hy : A * (P * pure (B j)) = val A j • (P*pure (B j)) := by
    rw [← mul_assoc,hc.eq,mul_assoc,block_l hb,Matrix.mul_smul]
  rw [← mul_assoc,← mul_assoc,mul_assoc _ P (pure _),sandwich ha hb hx hy,
    ← mul_assoc,mul_assoc (pure _) P V,mul_assoc (pure _) (P*V),hv,mul_zero,zero_mul,
    smul_zero]

theorem solve_step (ha : A.IsHermitian) (hb : Diagonalizes A B) (hc : Commute A P)
    {R : Op d} {g : ℝ} (hi : R * (A-t • (1:Op d)) = 1-P)
    (hy : A * Y = t • Y) (hp : P * Y = Y)
    (hv : P * V * P = 0) (hd : channel A B g V * Y = 0) :
    generator A B g V * Y = -(R * V * Y) := by
  let C := generator A B g V
  have hu : P * C * Y = 0 := by
    conv_lhs => rhs; rw [← hp]
    rw [← mul_assoc,show P*C*P = 0 from act_flat ha hb hc hv _,zero_mul]
  have he : (A-t • (1:Op d)) * C * Y = -(V * Y) := by
    rw [← commutator_equation ha hb,add_mul,bracket,sub_mul,mul_assoc _ A Y,
      hy,Matrix.mul_smul,add_eq_zero_iff_neg_eq] at hd
    rw [sub_mul,sub_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul]
    exact hd.symm
  have ht := congrArg (R * ·) he
  rw [← mul_assoc,← mul_assoc,hi,sub_mul,one_mul,sub_mul,hu,sub_zero,mul_neg,← mul_assoc] at ht
  exact ht

end General

variable {L : ℕ} [NeZero L] {x y κ e : ℝ} {B : Frame (Space L)} {V Y : Obs L}

theorem near_flat (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L + barrier)
    (hy' : exactH L x y κ * Y = e • Y) :
    flat L * Y = Y := by
  have hu := off_flat hL hl hx hy hm (show e-barrier ≤ refEnergy L x y κ + slack L by linarith)
  have ht : barrier • (1-flat L) ≤ offsetH L x y κ e * (1-flat L) := by
    rw [sub_smul,show exactH L x y κ - (e • (1:Obs L) - barrier • 1) = offsetH L x y κ e + barrier • 1 by unfold offsetH; abel,add_mul,Matrix.smul_mul,one_mul,
      two_mul,add_smul,add_le_add_iff_right] at hu
    exact hu
  have hv := reduced_right (flat_proj _) off_comm barrier_pos ht
  have hz : offsetH L x y κ e * Y = 0 := by
    rw [offsetH,sub_mul,hy',Matrix.smul_mul,one_mul,sub_self]
  have hh := congrArg (· * Y) hv
  rw [mul_assoc,hz,mul_zero,sub_mul,one_mul,eq_comm,sub_eq_zero] at hh
  exact hh.symm

theorem vanish (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L)
    (hb : Diagonalizes (exactH L x y κ) B) (hv : flat L * V * flat L = 0)
    (hY : exactH L x y κ * Y = e • Y) {g : ℝ} (hg : 0 < g) (hle : g ≤ barrier) :
    channel (exactH L x y κ) B g V * Y = 0 := by
  have ha : (exactH L x y κ).IsHermitian :=
    spinH_hermitian (le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL) _ _ _ _
  have hp := near_flat hL hl hx hy hm (he.trans (le_add_of_nonneg_right barrier_pos.le)) hY
  apply cut_kills ha hb hg hY
  intro X s hc hs
  have ht := congrArg star hc
  rw [star_mul,show star (exactH L x y κ) = exactH L x y κ from ha,star_smul,star_trivial s] at ht
  have hu := near_flat hL hl hx hy hm
    (show s ≤ refEnergy L x y κ + slack L + barrier by linarith) ht
  have hh := congrArg star hu
  rw [star_mul,star_star,show star (flat L) = flat L from (flat_proj L).isSelfAdjoint] at hh
  rw [← hh,← hp,mul_assoc X _ V,mul_assoc X,← mul_assoc (flat L * V),hv,zero_mul,mul_zero]

theorem first_order (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L)
    (hb : Diagonalizes (exactH L x y κ) B) (hv : flat L * V * flat L = 0)
    (hY : exactH L x y κ * Y = e • Y) {g : ℝ} (hg : 0 < g) (hle : g ≤ barrier) :
    generator (exactH L x y κ) B g V * Y = -(ray L x y κ e * V * Y) := by
  have ha : (exactH L x y κ).IsHermitian :=
    spinH_hermitian (le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL) _ _ _ _
  exact solve_step ha hb (base_flat _ _) (ray_right hL hl hx hy hm he) hY
    (near_flat hL hl hx hy hm (he.trans (le_add_of_nonneg_right barrier_pos.le)) hY)
    hv (vanish hL hl hx hy hm he hb hv hY hg hle)

end Frequency
end Kitaev
