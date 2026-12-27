module

public import Chiral.TwoSources
public import Chiral.GramBound

/-!
# Transferring both full residuals to the angular coefficient
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Frequency
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B C X Y V W Z P : Op d}

open Coupled
variable {a b c : Axis} {R T H : Op d} {L G : Axis → Op d}

variable [Nonempty d] {u v r s t w z ε c₀ : ℝ}

def Trial (R P T A : Op d) (L : Axis → Op d) (a : Axis) (W Z : Op d) (w z : ℝ) :=
  let F := residualW P T A L a W
  let H := residualZ P T A L a W Z
  P * W = W ∧ P * Z = Z ∧ gram R 1 F F ≤ w^2 ∧ gram R 1 H H ≤ z^2

theorem StarSystem.residual (h : StarSystem P T A L G) (hr : State R) (hl : EdgeClifford L)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t) (hb : ‖termR A G a‖ ≤ t)
    (hx : Trial R P T A L a W Z w z)
    (hs : z + 4*(t*w) ≤ s) (hd : t*s ≤ r) (hu : r*s + 11/4*r^2 ≤ u^2) :
    let D := termZ A L G a - Z
    gram R 1 D D ≤ r^2 ∧ gram R (metric T L) D D ≤ u^2 := by
  let D := termZ A L G a - Z
  have ha : P * D = D := by dsimp only [D]; rw [mul_sub,h.Zsector,hx.2.1]
  have he : gram R 1 (termW P A L G a - W) (termW P A L G a - W) ≤ (t*w)^2 := by
    rw [h.errorW a hx.1]
    exact gram_prod_bound hr hb hx.2.2.1
  have hf : gram R 1 ((4:ℝ) • (A*(termW P A L G a - W)))
      ((4:ℝ) • (A*(termW P A L G a - W))) ≤ (4*(t*w))^2 := by
    rw [gram_real,gram_real',gram_reflect h.center]
    linarith only [he]
  have hsn : 0 ≤ s := le_trans (by positivity) hs
  have hrn : 0 ≤ r := le_trans (by positivity) hd
  have hh : gram R 1 (price T L a * D) (price T L a * D) ≤ s^2 := by
    dsimp only [D]
    rw [h.errorZ a W Z]
    exact (gram_triangle hr zero_le_one hz (by positivity) hx.2.2.2 hf).trans
      (pow_le_pow_left₀ (by positivity) hs 2)
  have hq : gram R 1 D D ≤ r^2 := by
    have hj := gram_prod_bound hr hb hh
    rw [h.pull_back ha] at hj
    exact hj.trans (pow_le_pow_left₀ (by positivity) hd 2)
  exact ⟨hq,(gram_residual hr h.links hl hrn hsn hq hh).trans hu⟩

theorem StarSystem.certify (h : StarSystem P T A L G) (hr : State R) (hl : EdgeClifford L)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu' : 0 ≤ u) (hv : 0 ≤ v)
    (hb : ∀ a, ‖termR A G a‖ ≤ t) (W Z : Axis → Op d)
    (hx : ∀ a, Trial R P T A L a (W a) (Z a) w z)
    (hs : z + 4*(t*w) ≤ s) (hd : t*s ≤ r) (hu : r*s + 11/4*r^2 ≤ u^2)
    (hZ : ∀ a, gram R (metric T L) (Z a) (Z a) ≤ v^2)
    (he : |angular R (metric T L) Z - c₀| ≤ ε) :
    |coefficient R A T L G - c₀| ≤ ε + r + (2*v+u)*u := by
  have hsn : 0 ≤ s := le_trans (by positivity) hs
  exact h.two_sided hr hu' hv (le_trans (by positivity) hd) Z
    (fun a => h.residual hr hl hw hz ht (hb a) (hx a) hs hd hu) hZ he

end Wick
end Kitaev
