module

public import Chiral.TwoFlows
public import Chiral.MeasuredDrift

/-!
# Lipschitz estimates including every spatial moment of the filter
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

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

variable {J K : Obs L} {a₀ b₀ t t' δ : ℝ}

def Measures (p : Cell L) (n : ℕ) (M : Obs L →L[ℂ] Obs L) :=
  ∀ {X : Obs L} {d : ℝ}, Envelope p n X d 1 → ‖M X‖ ≤ d

theorem measure_env (h : ∀ M, Measures p n M → ‖M X‖ ≤ d) : Envelope p n X d 1 := by
  refine ⟨h (ContinuousLinearMap.id ℂ _) (fun hx => hx.norm),fun r => ?_⟩
  have hs (Y : Obs L) : ‖(((r:ℝ)+1)^n • loss (p,false) r) Y‖ =
      ‖loss (p,false) r Y‖ * ((r:ℝ)+1)^n := by
    rw [_root_.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  rw [one_pow,mul_one,← hs]
  apply h
  intro Y c hy
  rw [hs]
  simpa only [one_pow,mul_one] using hy.tail r

theorem measured {M : Obs L →L[ℂ] Obs L} (hm : Measures p n M)
    (ha : H.IsHermitian) (hv : Speed H 1 patchV) (hb : K.IsHermitian) (hw : Speed K 1 patchV)
    (hc : Scale.Small 1 (n+4) (H-K) c) (hx : Envelope p (n+4) X d 1) :
    Observed M H K X (moveBill n*d*c) (n+4+n) :=
  fun _ _ ht => hm (move_env ha hv hb hw hc hx ht)

variable {F : Frame (Space L)}

def motionFee (w : ℝ) (n j : ℕ) (d : ℝ) := driftPrice w (n+4+n) j*(moveBill n*d)

theorem filter_change (ha : H.IsHermitian) (hv : Speed H 1 patchV) (hd : Diagonalizes H D)
    (hb : K.IsHermitian) (hs : Speed K 1 patchV) (hf : Diagonalizes K F)
    (hc : Scale.Small 1 (n+4) (H-K) c) (hx : Envelope p (n+4) X d 1) (hw : 0 < w) :
    Envelope p n (channel H D w X-channel K F w X) (motionFee w n 1 d*c) 1 ∧
    Envelope p n (Frequency.generator H D w X-Frequency.generator K F w X)
      (motionFee w n 2 d*c) 1 := by
  have hn := moveBill_nn n
  have hu := hx.nn
  have hh := hc.nn
  constructor
  · apply measure_env
    intro M hm
    rw [motionFee,mul_assoc]
    exact (measured hm ha hv hb hs hc hx).channel ha hd hb hf hw
  apply measure_env
  intro M hm
  rw [motionFee,mul_assoc]
  exact (measured hm ha hv hb hs hc hx).generator (by positivity) ha hd hb hf hw

end PlaneSpin
end Kitaev
