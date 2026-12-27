module

public import Chiral.Ready

/-!
# Iteration of the propagation estimate with explicit margins
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {T S : Obs L → Obs L} {d e g z : ℝ}

variable {F : Frame (Space L)} {l D N : ℕ} {U : Obs L}

structure SpaceStep (l m : ℕ) (d e g u c v : ℝ) : Prop where
  large : 8 ≤ m
  nonneg : 0 ≤ d
  prev : 0 ≤ e
  pos : 0 < g
  ratio : 1 ≤ u
  time : e ≤ u*g
  costs : ∀ j ≤ l, allowances j m c
  power : 6*u ≤ c^m
  radius : 3*u*c*d ≤ v
  slack : (3*u*c*d)^(m+8) ≤ v^m

theorem SpaceStep.one (h : SpaceStep l m d e g u c v) : 1 ≤ c := (h.costs 0 (by omega)).1

theorem SpaceStep.ready (h : SpaceStep l m d e g u c v) (ha : A.IsHermitian)
    (ht : Timed A l d e) (hl : n+m+8 ≤ l) : Ready A n g v c :=
  ht.budget ha hl h.large h.nonneg h.prev h.pos h.ratio h.time
    (h.costs _ (by omega)) h.power h.radius h.slack

theorem SpaceStep.grow (h : SpaceStep l m d e g u c v) (hv : v ≤ w) :
    SpaceStep l m d e g u c w := by
  have := h.one
  have := h.nonneg
  have := h.ratio
  have ht := (show 0 ≤ 3*u*c*d by positivity).trans h.radius
  exact {h with radius := h.radius.trans hv,slack := h.slack.trans (pow_le_pow_left₀ ht hv _)}

theorem SpaceStep.move (h : SpaceStep l m d e g u c B) (ha : A.IsHermitian)
    (ht : Timed A l d e) (hl : n+4+6+m+8 ≤ l) (hn : 1 ≤ n) (hB : 0 < B)
    (hy : Y.IsHermitian) (hg : Small B (n+4+6) Y b) (hb : B^2*(c*b) ≤ g)
    (hw : 8*(c*B) ≤ w) :
    Timed (A+Y) n w g := by
  have hc := h.one
  have hh := h.ready ha ht hl
  have ht' : Timed A l (c*B) g := ht.next (by omega) h.nonneg h.prev h.ratio h.time
    hc (h.power.trans (pow_le_pow_right₀ hc (by omega)))
    (h.radius.trans (le_mul_of_one_le_left (by positivity) hc))
  have hv : Timed A n (c*B) g := fun t h₀ => (ht' t h₀).down (by omega) (by positivity)
  have hx := hv.add ha hy hn hB hc (h.costs n (by omega)).2.2.2.2.1 hh.short hg h.pos.le hb
  exact fun t h₀ => (hx t h₀).mono (by positivity) hw

end Scale
end Kitaev
