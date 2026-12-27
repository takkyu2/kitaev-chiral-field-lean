module

public import Chiral.ShellSeries

/-!
# An explicit relative bound with a last-window error vanishing in volume
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ t a : ℝ} {r J : ℕ}

theorem spin_costs {Q : Cell L → ℕ → Obs L} {A : Obs L}
    (ht : 0 < t) (hq : ∀ p, Nested (Q p))
    (hb : ∀ j, ∑ p, Q p j ≤ (8*budget r t j) • A) :
    Costs Q A (128*((r:ℝ)+1)^2/t) := by
  refine ⟨hq,by positivity,fun j => (hb j).trans_eq ?_⟩
  congr 1
  unfold budget area
  ring

omit [NeZero L] in
/-- Last complete window of an arbitrarily prescribed relative radius. -/
theorem last_window {M : ℕ} (hr : 0 < r) (hm : 0 < M) (h : M*r ≤ L) :
    ∃ j, M*radius r j ≤ L ∧ L < M*radius r (j+1) := by
  classical
  have he : ∃ j, L < M*radius r (j+1) := by
    refine ⟨L,?_⟩
    rw [radius,← mul_assoc]
    have hv : L < 16^(L+1) := by
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left (by decide : 2 ≤ 16) (L+1))).le
    exact hv.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases hJ : Nat.find he with
  | zero => simpa [radius] using h
  | succ j => exact le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega))

theorem last_error (ha : 0 ≤ a) {M : ℕ} (hh : L < M*radius r (J+1)) :
    (Fintype.card (Cell L):ℝ)*(2*decay a J) ≤
      2*a*(16*M*r:ℝ)^3/L := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hv : (L:ℝ) ≤ 16*M*r*16^J := by
    unfold radius at hh
    have he : (L:ℝ) ≤ M*(r*(16:ℝ)^(J+1)) := by exact_mod_cast hh.le
    rw [pow_succ] at he
    linarith only [he]
  have hu := pow_le_pow_left₀ hl.le hv 3
  rw [mul_pow (16*(M:ℝ)*r),← pow_mul,mul_comm J,pow_mul,show (16:ℝ)^3 = 4096 by norm_num] at hu
  simp only [Cell,Fintype.card_prod,ZMod.card,Nat.cast_mul,decay]
  rw [le_div_iff₀ hl]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hu ha]

def coeff (a : ℝ) (r : ℕ) (t : ℝ) := a*(128*((r:ℝ)+1)^2/t)*16385

theorem relative {X : Cell L → Obs L} (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ Patch.maxMass 80) (ht : 0 < t) (hb : t ≤ barrier) (ha : 0 ≤ a)
    {M : ℕ} (hr : 0 < r) (hM : 0 < M) (h : M*r ≤ L)
    (hX : ∀ i, (X i).IsHermitian) (hs : ∀ i, ‖X i‖ ≤ a)
    (hd : ∀ P, Family (masks L x y κ t) (radius r) (buffer r) P →
      ∀ p j, M*radius r j ≤ L → ‖X p * (∑ g, P g p j)‖ ≤ decay a j) :
    Bounds (∑ i, X i) (coeff a r t • shifted L x y κ + (2*a*(16*M*r:ℝ)^3/L) • (1:Obs L)) := by
  obtain ⟨P,hp,hn,hc⟩ := shell_price hL hx hy hm ht hb r
  obtain ⟨j,hj,hk⟩ := last_window hr hM h
  have hv : Small (alarm P) X a j := by
    refine ⟨ha,hX,hs,fun i l hl => ?_⟩
    rw [alarm,sub_sub_cancel]
    exact hd P hp i l ((Nat.mul_le_mul_left M (radius_inc r hl)).trans hj)
  exact ((spin_costs ht hn hc).relative hv (shifted_nn hL hx hy hm)).mono
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right (last_error ha hk) zero_le_one))

end Shell
end Kitaev
