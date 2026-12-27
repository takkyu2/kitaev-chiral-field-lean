module

public import Chiral.FlatError

/-!
# Single-cell movement of envelopes and slow powers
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

def shiftFee (n : ℕ) := (2:ℝ)*2^n

theorem shiftFee_ge (n : ℕ) : 2 ≤ shiftFee n :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem _root_.Kitaev.Scale.Envelope.hop (hx : Envelope q n X d 1) (hp : rad p q ≤ 1) :
    Envelope p n X (shiftFee n*d) 1 := by
  have hd := hx.nn
  have he : 2*d ≤ shiftFee n*d := mul_le_mul_of_nonneg_right (shiftFee_ge n) hd
  refine ⟨hx.norm.trans (by linarith),?_⟩
  rintro (_|r)
  · simp only [Nat.cast_zero,zero_add,one_pow,mul_one]
    exact (loss_le _ _ _).trans ((mul_le_mul_of_nonneg_left hx.norm (by norm_num)).trans he)
  have hh := (cut_spec (q,false) r X).1
  have hu : ‖loss (p,false) (r+1) X‖ ≤ 2*‖loss (q,false) r X‖ :=
    loss_app (hh.move (by change rad p q + r ≤ r+1; omega)) X
  have hw : ((↑(r+1:ℕ):ℝ)+1)^n ≤ (2*((r:ℝ)+1))^n := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  apply (mul_le_mul hu hw (by positivity) (by positivity)).trans
  rw [mul_pow,show 2*‖loss (q,false) r X‖ * (2^n*((r:ℝ)+1)^n) =
    shiftFee n*(‖loss (q,false) r X‖ * ((r:ℝ)+1)^n) by unfold shiftFee; ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.tail r) (by unfold shiftFee; positivity)

theorem _root_.Kitaev.Scale.Envelope.shrink (hx : Envelope p n X d 1) (hu : |u| ≤ 1) :
    Envelope p n (u • X) d 1 :=
  (hx.real _).mono zero_le_one (mul_le_of_le_one_left hx.nn hu) le_rfl

omit [NeZero L] in
theorem time_power (hs : Thermal.Slow s) (p : Cell L) (n : ℕ) : |s p ^ n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (slow_abs hs _)

omit [NeZero L] in
theorem power_step (hs : Thermal.Slow s) (hp : rad p q ≤ 1) (n : ℕ) :
    (L:ℝ) * |s p^n - s q^n| ≤ 64*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : (L:ℝ) * |s p-s q| ≤ 64 :=
      (hs.2 p q).trans (mul_le_of_le_one_right (by norm_num) (by exact_mod_cast hp))
    have he : s p^(n+1)-s q^(n+1) = s p^n*(s p-s q)+(s p^n-s q^n)*s q := by ring
    rw [he]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg L)).trans
    rw [abs_mul,abs_mul]
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (abs_nonneg _) (time_power hs p n))
      (mul_le_of_le_one_right (abs_nonneg _) (slow_abs hs q))) (Nat.cast_nonneg L)).trans
    rw [mul_add,Nat.cast_succ]
    linarith

omit [NeZero L] in
theorem back_rad (p : Cell L) (a : Axis) : rad p (p-offset L a) ≤ 1 := by
  rw [rad_symm]
  simpa only [sub_add_cancel] using offset_rad (p-offset L a) a

end PlaneSpin
end Kitaev
