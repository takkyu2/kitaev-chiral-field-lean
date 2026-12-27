module

public import Chiral.WickPath

/-!
# Ratio of six third-order paths to the three explicit chiral couplings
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

def twicePath (L G : Axis → Op d) (a b c : Axis) :=
  response L G a b c + response L G c b a

def sixPath (L G : Axis → Op d) :=
  twicePath L G 0 1 2 + twicePath L G 1 2 0 + twicePath L G 2 0 1

def three (L : Axis → Op d) := explicit L 0 + explicit L 1 + explicit L 2

def avgCross (R : Op d) (H : Axis → Axis → Op d) :=
  ((mean R (H 0 2)).re + (mean R (H 1 0)).re + (mean R (H 2 1)).re)/3

def coefficient (R A T : Op d) (L G : Axis → Op d) := avgCross R (cross A T L G)

omit [DecidableEq d] in
theorem mean_star (hr : State R) (A : Op d) : mean R (star A) = star (mean R A) :=
  mean_conjTranspose hr _

theorem reverse (hd : distinct a b c) : distinct c b a := by
  exact (by decide : ∀ a b c, distinct a b c → distinct c b a) _ _ _ hd

variable (h : StarSystem P T A L G) (wx : Wave X P T A L x) (wy : Wave Y P T A L y)
  (hc : Pair X Y) (hr : State R)
include h wx wy hc hr

theorem twice_pair (hd : distinct a b c) :
    mean R (pairD X Y (twicePath L G a b c)) =
      2 * Complex.I * ((mean R (cross A T L G a c)).re:ℂ) := by
  rw [twicePath,pair_add,response_pair h wx wy hc hd,
    response_pair h wx wy hc (reverse hd),← h.cross_star a c,mean_add,mean_smul,mean_smul,
    mean_star hr,Complex.star_def,← mul_add,Complex.add_conj]
  push_cast
  ring

theorem explicit_sum :
    mean R (pairD X Y (three L)) = 3 * Complex.I := by
  rw [three,pair_add,pair_add]
  simp only [explicit_pair h wx wy hc,mean_add,mean_smul,mean_one hr]
  ring

theorem ratio :
    mean R (pairD X Y (sixPath L G)) =
      ((2 * coefficient R A T L G : ℝ):ℂ) * mean R (pairD X Y (three L)) := by
  have hh {a b c : Axis} (hd : distinct a b c) := twice_pair h wx wy hc hr hd
  rw [explicit_sum h wx wy hc hr,sixPath,pair_add,pair_add,mean_add,mean_add,
    hh (by decide : distinct 0 1 2),hh (by decide : distinct 1 2 0),
    hh (by decide : distinct 2 0 1),coefficient,avgCross]
  push_cast
  ring

end Wick
end Kitaev
