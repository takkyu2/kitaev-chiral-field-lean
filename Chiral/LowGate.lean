module

public import Chiral.SettingCost
public import Chiral.PlanWindow

/-!
# The massive channel annihilates an entire low energy window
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

theorem first_trial (hm : NearModel x y κ) (hl : Even L) (hL : 2^246 ≤ L) :
    E (exactH L x y κ) 1 ≤ refEnergy L x y κ + slack L := by
  have ht := Coupled.trial hL hl hm.hx hm.hy hm.mass hm.small 0 0
  have hh : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hv : (exactH L x y κ).IsHermitian := spinH_hermitian hh _ _ _ _
  have hd : 3 ≤ Fintype.card (Space L) := le_trans (by decide : 3 ≤ 5) (five_le_dim L hh)
  apply (E_mono hv (by decide : 1 ≤ 1) (by decide) hd).trans
  simpa [Coupled.total,Coupled.perturb,mag] using ht

theorem massive_kill (hm : NearModel x y κ) (hl : Even L) (hL : 2^246 ≤ L)
    (hd : Diagonalizes (exactH L x y κ) D) (hv : flat L * V * flat L = 0)
    (hu : u ≤ 1/4000000) :
    Kills (exactH L x y κ) (E (exactH L x y κ) 1 + 2*u)
      (Frequency.channel (exactH L x y κ) D cutEnergy V) := by
  intro f e he hf
  let Y : Obs L := Matrix.of fun i _ => f i
  have hy : exactH L x y κ * Y = e • Y := by
    ext i j
    exact congrFun hf i
  have ht := first_trial hm hl hL
  have ha : (exactH L x y κ).IsHermitian :=
    spinH_hermitian (le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL) _ _ _ _
  have hp := near_flat hL hl hm.hx hm.hy hm.small
    (show e ≤ refEnergy L x y κ + slack L + barrier by
      unfold barrier; linarith) hy
  have hzero : Frequency.channel (exactH L x y κ) D cutEnergy V * Y = 0 := by
    apply cut_kills ha hd cutEnergy_pos hy
    intro X z hz hz'
    have hc := congrArg star hz
    rw [star_mul,ha.star_eq,star_smul,star_trivial z] at hc
    have hs := near_flat hL hl hm.hx hm.hy hm.small
      (show z ≤ refEnergy L x y κ + slack L + barrier by
        unfold cutEnergy barrier at *; linarith) hc
    have hh := congrArg star hs
    rw [star_mul,star_star,show star (flat L) = flat L from (flat_proj L).isSelfAdjoint] at hh
    rw [← hh,← hp,mul_assoc X _ V,mul_assoc X,← mul_assoc (flat L * V),hv,zero_mul,mul_zero]
  funext i
  exact congrFun (congrFun hzero i) 0

namespace Setting

def gate (M : Setting) (D : Frame (Space L)) (s : Cell L → ℝ) (p : Cell L) :=
  Frequency.channel (exactH L M.ax M.ay M.mass) D cutEnergy (linearAt s M.J M.h p)

theorem gate_kills (hm : NearModel M.ax M.ay M.mass) (hl : Even L) (hL : 2^246 ≤ L)
    (hd : Diagonalizes (exactH L M.ax M.ay M.mass) D) (hu : u ≤ 1/4000000)
    (s : Cell L → ℝ) (p : Cell L) :
    Kills (exactH L M.ax M.ay M.mass) (E (exactH L M.ax M.ay M.mass) 1 + 2*u)
      (M.gate D s p) :=
  massive_kill hm hl hL hd (linear_off hl s M.J M.h p) hu

theorem gate_herm (M : Setting) (D : Frame (Space L)) (s : Cell L → ℝ) (p : Cell L) :
    (M.gate D s p).IsHermitian :=
  channel_herm _ _ _ (linear_herm _ _ _ _)

end Setting

end PlaneSpin
end Kitaev
