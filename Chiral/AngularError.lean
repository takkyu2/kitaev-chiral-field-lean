module

public import Chiral.OneEdge

/-!
# Two-sided error transfer for angular trial Gram matrices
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

variable {b₀ u v r ε c₀ : ℝ}

theorem gram_perturb (hr : State R) (hb : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : gram R B (X-V) (X-V) ≤ u^2) (hy : gram R B (Y-W) (Y-W) ≤ u^2)
    (hx' : gram R B V V ≤ v^2) (hy' : gram R B W W ≤ v^2) :
    |gram R B X Y - gram R B V W| ≤ (2*v+u)*u := by
  have h₁ := gram_abs hr hb hx hy hu hu
  have h₂ := gram_abs hr hb hx hy' hu hv
  have h₃ := gram_abs hr hb hx' hy hv hu
  rw [show gram R B X Y - gram R B V W = gram R B (X-V) (Y-W) +
    gram R B (X-V) W + gram R B V (Y-W) by simp only [gram_sub,gram_sub']; ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)

theorem scalar_perturb (hr : State R) (hr' : 0 ≤ r)
    (hx : gram R 1 (X-V) (X-V) ≤ r^2) : |scalar R X - scalar R V| ≤ r := by
  have hh := gram_abs hr zero_le_one (show gram R 1 1 1 ≤ (1:ℝ)^2 by
    simp [gram,mean_one hr]) hx zero_le_one hr'
  simpa only [gram,scalar,star_one,one_mul,mean_sub,Complex.sub_re] using hh

theorem angular_perturb (hr : State R) (hb : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr' : 0 ≤ r)
    (Z z : Axis → Op d)
    (hz : ∀ a, gram R 1 (Z a-z a) (Z a-z a) ≤ r^2)
    (he : ∀ a, gram R B (Z a-z a) (Z a-z a) ≤ u^2)
    (ht : ∀ a, gram R B (z a) (z a) ≤ v^2) :
    |angular R B Z - angular R B z| ≤ r+(2*v+u)*u := by
  have hc (i j) := abs_le.mp (gram_perturb hr hb hu hv (he i) (he j) (ht i) (ht j))
  have hs (i) := abs_le.mp (scalar_perturb hr hr' (hz i))
  unfold angular
  rw [abs_le]
  constructor <;> linarith only [hc 0 2,hc 1 0,hc 2 1,hs 0,hs 1,hs 2]

theorem StarSystem.two_sided (h : StarSystem P T A L G) (hr : State R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr' : 0 ≤ r) (z : Axis → Op d)
    (hz : ∀ a, let D := termZ A L G a - z a; gram R 1 D D ≤ r^2 ∧ gram R (metric T L) D D ≤ u^2)
    (ht : ∀ a, gram R (metric T L) (z a) (z a) ≤ v^2)
    (hc : |angular R (metric T L) z - c₀| ≤ ε) :
    |coefficient R A T L G - c₀| ≤ ε + r + (2*v+u)*u := by
  rw [coefficient_eq hr]
  apply (abs_sub_le _ (angular R (metric T L) z) _).trans
  apply (add_le_add (angular_perturb hr (zero_le_one.trans h.metric_lower) hu hv hr' _ _
    (fun i => (hz i).1) (fun i => (hz i).2) ht) hc).trans_eq
  ring

end Wick
end Kitaev
