module

public import Chiral.DoubleCut

/-!
# Geometric summation of the localized relative errors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {Q : ι → ℕ → Op d} {X : ι → Op d} {A : Op d} {a b : ℝ} {J : ℕ}

def decay (a : ℝ) (j : ℕ) := a / 4096^j
def rate (a b : ℝ) (j : ℕ) := a*b*(16385-16384/2^j)

def approx (Q : ι → ℕ → Op d) (X : ι → Op d) (j : ℕ) := ∑ i, clip (Q i j) (X i)

structure Costs (Q : ι → ℕ → Op d) (A : Op d) (b : ℝ) : Prop where
  nest : ∀ i, Nested (Q i)
  nonneg : 0 ≤ b
  total : ∀ j, ∑ i, Q i j ≤ (b*2048^j) • A

structure Small (Q : ι → ℕ → Op d) (X : ι → Op d) (a : ℝ) (J : ℕ) : Prop where
  coeff : 0 ≤ a
  herm : ∀ i, (X i).IsHermitian
  size : ∀ i, ‖X i‖ ≤ a
  columns : ∀ i j, j ≤ J → ‖X i*(1-Q i j)‖ ≤ decay a j

theorem rate_step (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    rate a b j + (2*decay a j+2*decay a (j+1))*(b*2048^(j+1)) ≤ rate a b (j+1) := by
  have he : decay a (j+1) ≤ decay a j := by
    apply div_le_div_of_nonneg_left ha (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show 2*decay a j+2*decay a (j+1) ≤ 4*decay a j by linarith) (by positivity :
      0 ≤ b*2048^(j+1)))).trans_eq
  rw [rate,rate,decay,show (4096:ℝ) = 2*2048 by norm_num,mul_pow,pow_succ,pow_succ]
  field_simp
  ring

theorem Costs.weigh (h : Costs Q A b) {e : ℝ} (he : 0 ≤ e) (j : ℕ)
    {V : ι → Op d} (hv : ∀ i, Bounds (V i) (e • Q i j)) :
    Bounds (∑ i, V i) ((e*(b*2048^j)) • A) := by
  apply (Bounds.sum hv).mono
  rw [← Finset.smul_sum,mul_smul]
  exact smul_le_smul_of_nonneg_left (h.total j) he

theorem Costs.accumulate (h : Costs Q A b) (hx : Small Q X a J) (ha : 0 ≤ A)
    {j : ℕ} (hj : j ≤ J) : Bounds (approx Q X j) (rate a b j • A) := by
  induction j with
  | zero =>
    rw [show rate a b 0 = a * (b*2048^0) by unfold rate; ring]
    apply h.weigh hx.coeff
    intro i
    have hp := (h.nest i).proj 0
    apply Bounds.of_support hp (herm_clip hp (hx.herm _)) _
      ((Swap.compress_norm hp _).trans (hx.size i))
    rw [clip,← mul_assoc,← mul_assoc,hp.isIdempotentElem.eq]
  | succ j ih =>
    have hv := hx.coeff
    have hn : 0 ≤ 2*decay a j + 2*decay a (j+1) := by unfold decay; positivity
    have hu := h.weigh hn (j+1) (fun i =>
      diff_clip ((h.nest i).proj j) ((h.nest i).proj (j+1)) ((h.nest i).inc j)
        (hx.herm i) (hx.columns i j (by omega)) (hx.columns i (j+1) hj))
    rw [Finset.sum_sub_distrib] at hu
    have hh := (ih (by omega)).plus hu
    change Bounds (approx Q X j + (approx Q X (j+1) - approx Q X j)) _ at hh
    rw [add_comm,sub_add_cancel] at hh
    exact hh.mono (smul_le_smul_of_nonneg_right (rate_step hv h.nonneg j) ha)

theorem Costs.relative (h : Costs Q A b) (hx : Small Q X a J) (ha : 0 ≤ A) :
    Bounds (∑ i, X i) ((a*b*16385) • A + ((Fintype.card ι:ℝ)*(2*decay a J)) • (1:Op d)) := by
  have hu := h.accumulate hx ha (j := J) le_rfl
  have hr : rate a b J ≤ a*b*16385 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (mul_nonneg hx.coeff h.nonneg)
  have hv := Bounds.sum (fun i => Bounds.of_norm ((hx.herm i).sub
    (herm_clip ((h.nest i).proj J) (hx.herm _))) ((clip_error ((h.nest i).proj J)
      (hx.herm _)).trans (mul_le_mul_of_nonneg_left (hx.columns i J le_rfl) (by norm_num))))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul] at hv
  have hh := (hu.mono (smul_le_smul_of_nonneg_right hr ha)).add hv
  unfold approx at hh
  rwa [add_comm,sub_add_cancel] at hh

end Shell
end Kitaev
