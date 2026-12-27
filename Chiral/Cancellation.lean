module

public import Chiral.WindowSetup
public import Chiral.SixthTail

/-!
# Relative form bound for localized spin terms that annihilate low energies
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w d : ℕ} {x y κ t C a b u e z : ℝ} {X Y P Z V : Obs L}
variable {B F D : Op (Pin L)}

variable {v : ℝ} {T : Cell L → Obs L}

theorem Setup.all_columns (h : Setup r n m d C t e v) (hL : 2^246 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hκ : |κ| ≤ Patch.maxMass 80)
    (hf : fits L r t (bulkGap x y κ)) (ha : 0 ≤ a) (hh : V.IsHermitian)
    (ho : LocalSix p V a v) (hs : ‖V‖ ≤ a) (he : Kills (exactH L x y κ) (Paths.high L x y κ + e) V)
    {Q : Gauge L → Cell L → ℕ → Obs L}
    (hq : Family (masks L x y κ t) (radius r) (buffer r) Q)
    (hj : 32*radius r j ≤ L) :
    ‖V * ∑ g, Q g p j‖ ≤ decay a j := by
  obtain ⟨k,P,hp,hn,hb⟩ := choose_slice hL hl hx hy hk hκ
  have h₂ : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hd := h.depth.trans (depth_ge d j)
  have hm := h.order.trans (order_ge m j)
  have ht := h.steps
  obtain ⟨h₁,h₂',h₃⟩ := inside_shell h.extent (le_trans (by decide) (h.steps.trans h.order)) j
  have hu := scale_moment h.frequency h.energy (Nat.div_le_self (radius r j) 2)
    (le_trans (by decide) ht) h.moments
  have hw := scale_move p h.cutoff.pos h.frequency ht h.smooth
    (Nat.div_le_self (radius r j) 4) (Nat.div_le_self (radius r j) 2)
  have hb' : Cancels k x y κ e V := he.mono (add_le_add hb le_rfl)
  exact h.cutoff.family_column h₂ hl hx hy hk (hκ.trans (Patch.maxMass_le _))
    h.frequency (h.freq j) hf.2.1 (by omega) hd h₁ h₂' h₃ hj (by omega) hm hp hn hh.star_eq
    hb' h.energy hs (ho.small ha h.length h.reach j)
    (scale_parity (gap_positive hx hy hk) (Nat.div_le_self _ 4) hf.2.2) hu hw hq

theorem Setup.relative_bound (h : Setup r n m d C t e v) (hL : 2^246 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hκ : |κ| ≤ Patch.maxMass 80)
    (hf : fits L r t (bulkGap x y κ)) (ha : 0 ≤ a) (hh : ∀ p, (T p).IsHermitian)
    (ho : ∀ p, LocalSix p (T p) a v) (hs : ∀ p, ‖T p‖ ≤ a)
    (he : ∀ p, Kills (exactH L x y κ) (Paths.high L x y κ + e) (T p)) :
    Bounds (∑ p, T p) (coeff a r t • shifted L x y κ + shellRemainder L r a • (1:Obs L)) := by
  have hv := relative hL hx hy hκ h.frequency h.ceiling ha h.radius_pos
    (by decide : 0 < (32:ℕ)) hf.1 hh hs (fun _ hq p _ hj =>
      h.all_columns hL hl hx hy hk hκ hf ha (hh p) (ho p) (hs p) (he p) hq hj)
  simpa only [Nat.cast_ofNat,show (16:ℝ)*32=512 by norm_num,shellRemainder] using hv

end Shell
end Kitaev
