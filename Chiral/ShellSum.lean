module

public import Chiral.NodeChange

/-!
# Summing volume-independent changes shell by shell
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

open Scale Propagation
variable {δ c v u' : ℝ}

def growth (n : ℕ) : ℝ := 1 + 512*(1-((n:ℝ)+1)⁻¹)

theorem growth_top (n : ℕ) : growth n ≤ 513 := by
  unfold growth
  linarith only [show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity]

theorem shell_growth (hc : 0 ≤ c) (hu : 0 ≤ u) (hd : u*((r:ℝ)+1)^10 ≤ d) :
    c*((↑(r+1:ℕ):ℝ)+1)^8*u + c*d*growth r ≤ c*d*growth (r+1) := by
  apply le_of_sub_nonneg
  rw [show c*d*growth (r+1) - (c*((↑(r+1:ℕ):ℝ)+1)^8*u + c*d*growth r) =
      c*(d*(growth (r+1)-growth r)-((↑(r+1:ℕ):ℝ)+1)^8*u) by ring]
  apply mul_nonneg hc
  rw [sub_nonneg,growth,growth,Nat.cast_succ]
  generalize ht : (r:ℝ)+1 = t at *
  have hp : 1 ≤ t := by rw [← ht];simp
  have hz : 0 < t := by linarith
  have hs : (1:ℝ)+512*(1-t⁻¹) ≤ 1+512*(1-(t+1)⁻¹) := by
    linarith [one_div_le_one_div_of_le hz (by linarith : t ≤ t+1),one_div t,one_div (t+1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hs))
  field_simp
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ t+1) (by linarith : t+1 ≤ 2*t) 9
  nlinarith only [mul_le_mul_of_nonneg_left he hu]

theorem step_clip (p : Cell L) (r : ℕ) (X : Obs L) :
    Local (p,false) (r+1) (Soft.clip p (r+1) X-Soft.clip p r X) ∧
    ‖Soft.clip p (r+1) X-Soft.clip p r X‖ ≤ ‖loss (p,false) r X‖ := by
  have hs := widen (cut_spec (p,false) r X).1 (Nat.le_succ r)
  refine ⟨(cut_spec _ _ _).1.sub hs,?_⟩
  have he := (cut_spec (p,false) (r+1) (X-Soft.clip p r X)).2.2.1
  rw [map_sub,(cut_spec _ _ _).2.1 hs] at he
  exact he

theorem shell_sum (F : ℕ → Obs L → ℂ) (hc : 0 ≤ c) (hv : Envelope p 10 X d 1)
    (hadd : ∀ n V W, F n (V-W) = F n V - F n W)
    (hs : ∀ r, r+1 < L/2 → ∀ V, Local (p,false) r V → F r V = F (r+1) V)
    (hb : ∀ r, r < L/2 → ∀ V, Local (p,false) r V →
      ‖F r V‖ ≤ c*((r:ℝ)+1)^8*‖V‖) (hr : r < L/2) :
    ‖F r (Soft.clip p r X)‖ ≤ c*d*growth r := by
  induction r with
  | zero =>
    apply (hb 0 hr _ (cut_spec _ _ _).1).trans
    norm_num [growth]
    exact mul_le_mul_of_nonneg_left ((cut_spec _ _ _).2.2.1.trans hv.norm) hc
  | succ r ih =>
    have ha := hv.tail r
    rw [one_pow,mul_one] at ha
    have hh := step_clip p r X
    apply (norm_le_norm_sub_add _ (F r (Soft.clip p r X))).trans
    apply le_trans _ (shell_growth hc (norm_nonneg _) ha)
    apply add_le_add _ (ih (by omega))
    rw [hs r hr _ (cut_spec _ _ _).1,← hadd]
    exact (hb _ hr _ hh.1).trans (mul_le_mul_of_nonneg_left hh.2 (by positivity))

end PlaneSpin
end Kitaev
