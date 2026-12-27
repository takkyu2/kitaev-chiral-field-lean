module

public import Chiral.Gram

/-!
# Averaged one-direction bounds and a rotation-independent energy estimate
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

def scalar (R X : Op d) := (mean R X).re

def angular (R B : Op d) (V : Axis → Op d) :=
  (gram R B (V 0) (V 2) + gram R B (V 1) (V 0) + gram R B (V 2) (V 1) -
    (scalar R (V 0) + scalar R (V 1) + scalar R (V 2))) / 3

theorem cross_scalar (hr : State R) (A T : Op d) (L G : Axis → Op d) (a c : Axis) :
    scalar R (cross A T L G a c) =
      gram R (metric T L) (termZ A L G a) (termZ A L G c) -
        (scalar R (termZ A L G a) + scalar R (termZ A L G c))/2 := by
  unfold scalar cross gram
  rw [mean_sub,mean_smul,mean_add,mean_star hr,Complex.star_def,Complex.sub_re,
    show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.re_ofReal_mul,Complex.add_re,Complex.conj_re]
  ring

theorem coefficient_eq (hr : State R) (A T : Op d) (L G : Axis → Op d) :
    coefficient R A T L G = angular R (metric T L) (termZ A L G) := by
  change (scalar R (cross A T L G 0 2) + scalar R (cross A T L G 1 0) +
    scalar R (cross A T L G 2 1))/3 = _
  rw [cross_scalar hr,cross_scalar hr,cross_scalar hr,angular]
  ring

def avgZ (R : Op d) (V : Axis → Op d) :=
  (scalar R (V 0) + scalar R (V 1) + scalar R (V 2))/3

def avgB (R B : Op d) (V : Axis → Op d) :=
  (gram R B (V 0) (V 0) + gram R B (V 1) (V 1) + gram R B (V 2) (V 2))/3

def avgO (R B : Op d) (V : Axis → Op d) :=
  (gram R B 1 (V 0) + gram R B 1 (V 1) + gram R B 1 (V 2))/3

theorem gram_three (hr : State R) (hb : 0 ≤ B) (V : Axis → Op d) :
    9 * avgO R B V ^ 2 ≤ scalar R B * (3 * avgB R B V +
      6 * (angular R B V + avgZ R V)) := by
  have hh := gram_cs hr hb 1 (V 0+V 1+V 2)
  have hs := gram_symm hr (show star B = B from hb.isSelfAdjoint)
  have he : gram R B 1 1 = scalar R B := by simp [gram,scalar]
  simp only [gram_add,gram_add',he] at hh
  rw [hs (V 2) (V 0),hs (V 0) (V 1),hs (V 1) (V 2)] at hh
  unfold avgO avgB angular avgZ
  linarith only [hh]

theorem StarSystem.one_edge (h : StarSystem P T A L G) (hr : State R) :
    let B := metric T L
    let V := termZ A L G
    1 ≤ scalar R B ∧
    9 * avgO R B V ^ 2 ≤ scalar R B * (3 * avgB R B V +
      6 * (coefficient R A T L G + avgZ R V)) := by
  constructor
  · have hx := re_mean_mono hr h.metric_lower
    rw [mean_one hr,Complex.one_re] at hx
    exact hx
  rw [coefficient_eq hr]
  exact gram_three hr (zero_le_one.trans h.metric_lower) _

end Wick
end Kitaev
