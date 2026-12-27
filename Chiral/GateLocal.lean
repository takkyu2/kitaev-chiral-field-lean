module

public import Chiral.LowGate
public import Chiral.AdjustedLocal
public import Chiral.ObservedLocal

/-!
# Changing the unperturbed filter costs a cubic local error and zero flux compression
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

open Thermal
variable {M : Setting}

open Schedule

theorem massive_speed (hm : NearModel x y κ) (L : ℕ) [NeZero L] :
    Speed (exactH L x y κ) 1 patchV := by
  have hc : |κ| ≤ 1/100 := hm.small.trans (by norm_num [Patch.maxMass])
  have hv : Propagation.strength (exchange x y) 0 0 κ ≤ 4 := by
    have h := hm.hx.pos
    have k := hm.hy.pos
    simp [Propagation.strength,exchange,Fin.sum_univ_three,Axis,abs_of_pos h,abs_of_pos k]
    linarith [hm.hx.2,hm.hy.2]
  obtain ⟨F,he,hf⟩ := spin_layer L (exchange x y) 0 0 κ
  have hs : Layer (exactH L x y κ) 1 4 := ⟨F,he,fun p => (hf p).mono hv⟩
  simpa only [patchV,Nat.cast_one,mul_one,one_mul] using hs.speed (μ := 1) zero_le_one

def Setting.switch (M : Setting) (D : Frame (Space L)) (s : Cell L → ℝ) (p : Cell L) :=
  slow M.x M.y cutEnergy (linearAt s M.J M.h p) - M.gate D s p

theorem switch_herm (M : Setting) (D : Frame (Space L)) (s : Cell L → ℝ) (p : Cell L) :
    (M.switch D s p).IsHermitian :=
  (channel_herm _ _ _ (linear_herm _ _ _ _)).sub (M.gate_herm _ _ _)

theorem switch_off (hL : 2 ≤ L) (hl : Even L)
    (hd : Diagonalizes (exactH L M.ax M.ay M.mass) D) (s : Cell L → ℝ) (p : Cell L) :
    flat L * M.switch D s p * flat L = 0 := by
  have hh : (exactH L M.ax M.ay M.mass).IsHermitian := spinH_hermitian hL _ _ _ _
  have hv := linear_off hl s M.J M.h p
  rw [Setting.switch,mul_sub,sub_mul,slow,Setting.gate,Frequency.channel,Frequency.channel,
    act_flat (static_all _ _ _) (chosen_diag _ _ _) (base_flat _ _) hv,
    act_flat hh hd (base_flat _ _) hv,sub_self]

def switchFee (n : ℕ) := motionFee cutEnergy n 1 (firstFee (n+4))*(2*correctCap)

namespace WeakField
variable (hM : WeakField M u)
include hM

theorem base_small (L : ℕ) [NeZero L] (n : ℕ) :
    Scale.Small 1 n (exactH L M.x M.y 0 - exactH L M.ax M.ay M.mass)
      (2*(correctCap*u^2)) := by
  apply layer_small
  refine ⟨fun p => -M.correction p,?_,fun p => (hM.correct_piece p).neg⟩
  rw [M.correction_total,Finset.sum_neg_distrib]
  abel

variable (hs : Slow s) (hm : NearModel M.ax M.ay M.mass)
variable (hd : Diagonalizes (exactH L M.ax M.ay M.mass) D) (hL : 2 ≤ L)
include hs hm hd hL

theorem gate_cell (p : Cell L) (n : ℕ) :
    Envelope p n (M.gate D s p) (slowFee n*u) 1 := by
  have hh : (exactH L M.ax M.ay M.mass).IsHermitian := spinH_hermitian hL _ _ _ _
  rw [slowFee,slowBill,mul_assoc]
  exact profile_one ((linear_piece hM.weak hs p).channel hh (massive_speed hm _)
    hd cutEnergy_pos) _

theorem switch_cell (p : Cell L) (n : ℕ) :
    Envelope p n (M.switch D s p) (switchFee n*u^3) 1 := by
  have hh : (exactH L M.ax M.ay M.mass).IsHermitian := spinH_hermitian hL _ _ _ _
  have he := (filter_change (static_all _ _ _) (bare_speed hM.hx hM.hy _) (chosen_diag _ _ _)
    hh (massive_speed hm _) hd (hM.base_small L (n+4)) (hM.first_env hs p (n+4))
    cutEnergy_pos).1
  apply he.mono zero_le_one _ le_rfl
  exact le_of_eq (by unfold switchFee motionFee; ring)

end WeakField

end PlaneSpin
end Kitaev
