module

public import Chiral.ProjectedVariance
public import Chiral.BandDissipation

/-!
# A uniform Poincaré estimate for local spin excitations with vanishing size error
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Excitation
open Filter Majorana Swap Shell Paths Matter Bloch Coupled Frequency Thermal
open scoped MatrixOrder

open Topology
variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P R : Op d} {F : Frame d}
variable {g u s t w : ℝ} {z : ℂ}
open WeakSpin
variable {Q : Input} {a b C e ε : ℝ} {L : ℕ} [NeZero L]
variable {D : Frame (Space L)} {Z O : Obs L} {i : Site L}

def variance (R X : Op d) := (mean R (star X * X)).re - ‖mean R X‖^2

def work (H R X : Op d) := (mean R (star X * bracket H X)).re

theorem finite (hh : H.IsHermitian) (hf : Diagonalizes H F) (hd : 4 ≤ Fintype.card d)
    (hr : InBand F R) (hp : 0 ≤ g) (hg : g ≤ E H 4 - E H 3) (hw : E H 3 - E H 1 ≤ w)
    (hs : ‖band F * X * band F - z • band F‖ ≤ s * ‖X‖) :
    g * variance R X ≤ work H R X + (w + g*(2*s)^2)*‖X‖^2 := by
  unfold variance work
  nlinarith only [dissipation hh hf hd hr hg hw X,
    mul_le_mul_of_nonneg_left (overlap hr hs) hp]

def loss (K g a C : ℝ) (L : ℕ) :=
  C*K*(L:ℝ)^2*Real.exp (-(a*L)) + g*(2*(C*Real.exp (-(a*L))))^2

theorem decay (ha : 0 < a) (K g C : ℝ) :
    Tendsto (loss K g a C) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => Real.exp (-(a*n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop ha)
  have hc := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) a ha).comp hn
  simp only [Function.comp_def,Real.rpow_natCast] at hc
  unfold loss
  simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_assoc,neg_mul] using
    (hc.const_mul (C*K)).add (((hh.const_mul C).const_mul 2).pow 2 |>.const_mul g)

def Poincare (Q : Input) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    ∀ D R, Diagonalizes (Q.H L) D → InBand D R →
    ∀ i X, Local i (L/32) X →
      Q.M/2 * variance R X ≤ work (Q.H L) R X + ε * ‖X‖^2

theorem poincare (h : SpinPhase Q e) : Poincare Q := by
  obtain ⟨hm,a,C,ha,hC,hh⟩ := h
  intro ε hε
  filter_upwards [hh,(decay ha Q.energy (Q.M/2) C).eventually (ge_mem_nhds hε)] with L hL he
  intro inst hl D R hD hR i X hX
  obtain ⟨⟨hh,hd,hw,_,hs⟩,hg,_⟩ := hL hl
  obtain ⟨z,hz⟩ := (hs D hD).2.2.2.1 i X hX
  exact (finite hh hD hd hR (by positivity) hg hw hz).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) _)

end Excitation
end Kitaev
