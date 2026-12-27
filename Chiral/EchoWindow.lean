module

public import Chiral.EchoWave

/-!
# Common limit after integration against a scaled Schwartz kernel
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


open MeasureTheory

def through (g : ℝ) (P : ℝ → Family) : Family :=
  fun t => ∫ r, windowed g (fun s => P s t) r

variable {g : ℝ} {P Q : ℝ → Family}

theorem small_through (hg : 0 < g) (h : Small A)
    (hp : ∀ t r, ‖P r t‖ ≤ ‖A t‖ * |r|^n) : Small (through g P) := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨moment n * (c * timeScale g^n),mul_nonneg (moment_nn _)
    (mul_nonneg hc (pow_nonneg (time_pos hg).le _)),
    fun t ht => window_norm hg (fun r => (hp t r).trans (mul_le_mul_of_nonneg_right
      (h t ht) (by positivity)))⟩

theorem through_echo (hg : 0 < g) (ha : Small A) (hb : Small B)
    (h : ∀ r, Seen (P r) (Q (-r)))
    (hp : ∀ t : View, Continuous (fun r => P r t))
    (hq : ∀ t : View, Continuous (fun r => Q r t))
    (ht : ∀ t r, ‖P r t‖ ≤ ‖A t‖ * |r|^n)
    (hu : ∀ t r, ‖Q r t‖ ≤ ‖B t‖ * |r|^n) : Echo (through g P) (through g Q) := by
  refine ⟨small_through hg ha ht,small_through hg hb hu,?_⟩
  obtain ⟨c,hc,ha⟩ := ha
  obtain ⟨d,hd,hb⟩ := hb
  let P' (r : ℝ) : Family := wave r • P (timeScale g*r)
  let Q' (r : ℝ) : Family := star (wave r) • Q (-(timeScale g*r))
  have hp' (t : View) : Integrable (fun r => P' r t) :=
    window_int hg (hp t) (ht t)
  have hq' (t : View) : Integrable (fun r => Q' r t) := by
    have he (r : ℝ) : Q' r t = windowed g (fun s => Q s t) (-r) := by
      simp only [Q',Pi.smul_apply,wave_real,windowed,mul_neg]
    simp_rw [he]
    exact (window_int hg (hq t) (hu t)).comp_neg
  have h' (r : ℝ) : Seen (P' r) (Q' r) := by
    intro x y F G hp
    exact Seen.smul (h _) _ hp
  have he : through g Q = fun t => ∫ r, Q' r t := by
    funext t
    exact window_reverse g (fun s => Q s t)
  rw [he]
  intro x y F G hf
  refine Seen.integral h' hp' hq' ((wave.integrable_pow_mul volume n).mul_const
    ((c+d)*timeScale g^n)) ?_ hf
  intro t hl r
  constructor
  · exact window_le hg (F := fun s => P s t) (C := c+d) (fun r =>
      (ht t r).trans (mul_le_mul_of_nonneg_right ((ha t hl).trans (by linarith)) (by positivity))) _
  have hs := window_le hg (F := fun s => Q s t) (C := c+d) (n := n) (fun r =>
    (hu t r).trans (mul_le_mul_of_nonneg_right ((hb t hl).trans (by linarith)) (by positivity))) (-r)
  simpa only [Q',Pi.smul_apply,wave_real,windowed,mul_neg,norm_neg,wave_even] using hs

end PlaneSpin
end Kitaev
