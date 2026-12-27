module

public import Chiral.FlatError
public import Chiral.NodeCancel

/-!
# Passing inverse-length errors through the clipped soft-mode test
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

variable {G F : Cell L → Obs L} {c ε δ a₀ b₀ : ℝ}

theorem Sample.form_flat (σ : Sample x y) (X : Obs σ.t.side)
    (a b : ℝ) (r : ℕ) (e l f h : Bool) :
    σ.formAt a b r X e l f h =
      σ.formAt a b r (Kitaev.flat σ.t.side * X * Kitaev.flat σ.t.side) e l f h := by
  apply sub_eq_zero.mp
  rw [← σ.form_sub]
  apply σ.form_neutral
  rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc,(flat_proj _).isIdempotentElem.eq,
    mul_assoc _ (Kitaev.flat _), (flat_proj _).isIdempotentElem.eq,sub_self]

theorem Sample.form_error (σ : Sample x y) {U V : Obs σ.t.side} (hx : Near a₀)
    (hy : Near b₀) (hd : FlatError U V d) (r : ℕ)
    (he : 64*((r:ℝ)+1)^4*d ≤ (σ.t.side:ℝ)*ε) (e l f h : Bool) :
    ‖σ.formAt a₀ b₀ r (U-V) e l f h‖ ≤ ε := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < σ.t.side by have := σ.big; omega) : 0 < (σ.t.side:ℝ))
  rw [σ.form_flat]
  apply (mul_le_mul_of_nonneg_left (σ.form_bound hx hy _ _ _ _ _ _) (by positivity)).trans
  rw [mul_sub,sub_mul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans he

theorem Sample.clip_any (s : Sample u v) (hx : Near x) (hy : Near y)
    {X : Obs s.t.side} (hv : Envelope s.t.center (m+6) X d 1) (r : ℕ) (e l f h : Bool) :
    ‖s.formAt x y r (Soft.clip s.t.center r X) e l f h - s.formAt x y r X e l f h‖ ≤
      allowance d m r := by
  rw [norm_sub_rev]
  apply (s.form_loss hx hy _ _ _ _ _ _ _).trans
  have hh := hv.tail r
  rw [one_pow,mul_one] at hh
  rw [allowance,le_div_iff₀ (by positivity)]
  apply le_trans (b := 64*(‖loss (s.t.center,false) r X‖ * ((r:ℝ)+1)^(m+5)))
  · exact le_of_eq (by rw [pow_add,pow_succ]; ring)
  have : 0 ≤ d := hv.nn
  have ht : ((r:ℝ)+1)^(m+5) ≤ ((r:ℝ)+1)^(m+6) :=
    pow_le_pow_right₀ (by simp) (by omega)
  linarith only [this,hh,mul_le_mul_of_nonneg_left ht (norm_nonneg (loss (s.t.center,false) r X))]

theorem Pass.replace (ha : Near a₀) (hb : Near b₀)
    (hl : Even L) (hL : 2 ≤ L) (hr : 2*r < L) (hm : |κ| ≤ 1)
    (hP : Slice g x y κ P) (hn : P ≠ 0) (hf : Pass g a₀ b₀ P r F c)
    (hv : ∀ p, Envelope p (m+6) (G p-F p) d 1)
    (hd : ∀ p, FlatError (G p) (F p) δ) (he : 64*((r:ℝ)+1)^4*δ ≤ (L:ℝ)*ε) :
    Pass g a₀ b₀ P r G (c+(allowance d m r + ε)) := by
  intro p
  let σ := sampleOf hL hl hm hP hn p false
  apply σ.at_nodes rfl hr ha hb
  intro e l f h
  have hf' : ‖σ.formAt a₀ b₀ r (Soft.clip p r (F p)) e l f h‖ ≤ c := by
    rw [← σ.norm_response rfl hr ha hb]
    exact hf p e l f h
  have hh := σ.clip_any ha hb (X := G p-F p) (hv p) r e l f h
  have hu := σ.form_error ha hb (U := G p) (V := F p) (hd p) r he e l f h
  have ht : ‖σ.formAt a₀ b₀ r (Soft.clip p r (G p-F p)) e l f h‖ ≤ allowance d m r+ε :=
    (norm_le_norm_sub_add _ _).trans (add_le_add hh hu)
  have hc : Soft.clip p r (G p-F p) = Soft.clip p r (G p)-Soft.clip p r (F p) :=
    map_sub (Propagation.cut (p,false) r) _ _
  erw [hc,σ.form_sub] at ht
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add ht hf')

end PlaneSpin
end Kitaev
