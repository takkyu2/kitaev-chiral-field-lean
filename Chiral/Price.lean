module

public import Chiral.PeriodicCoefficient

/-!
# Sharp local relative control of the Gram metric by a reversed edge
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

def difference (L : Axis → Op d) (a : Axis) := (∑ b, L b) - (2:ℂ) • L a

def price (T : Op d) (L : Axis → Op d) (a : Axis) := T + (2:ℂ) • L a

def EdgeClifford (L : Axis → Op d) :=
  (∀ a, L a * L a = 1) ∧ ∀ a b, a ≠ b → L a * L b = -(L b * L a)

theorem difference_star (h : ∀ b, star (L b) = L b) (a : Axis) :
    star (difference L a) = difference L a := by
  simp only [difference,star_sub,star_sum,h,star_smul,star_ofNat]

theorem difference_sq (h : EdgeClifford L) (a : Axis) :
    difference L a * difference L a = (3:ℂ) • (1:Op d) := by
  rw [difference,Fin.sum_univ_three,two_smul]
  fin_cases a <;> norm_num only [Fin.reduceFinMk] <;>
    simp only [mul_sub,sub_mul,mul_add,add_mul,h.1,
      h.2 0 1 (by decide),h.2 0 2 (by decide),h.2 1 2 (by decide)] <;> module

theorem difference_norm [Nonempty d] (hh : ∀ b, star (L b) = L b) (h : EdgeClifford L) (a : Axis) :
    ‖difference L a‖ ^ 2 = 3 := by
  rw [sq,← CStarRing.norm_star_mul_self,difference_star hh,difference_sq h,
    norm_smul,norm_one,mul_one]
  norm_num

omit [Fintype d] in
theorem metric_decompose (T : Op d) (L : Axis → Op d) (a : Axis) :
    metric T L = 1 + price T L a + difference L a := by
  unfold metric price difference
  abel

end Wick
namespace Wick
open Majorana Coupled
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
variable {U : Site L → Op d} {i : Site L}

omit [NeZero L] in
theorem link_mul (h : Legs U) (i : Site L) (a b : Axis) :
    linkAt U i a * linkAt U i b = star (U (nbr i a)) * U (nbr i b) := by
  have hx : -Complex.I * signAt i * (-Complex.I * signAt i) = -1 := by
    rw [mul_mul_mul_comm,neg_mul_neg,Complex.I_mul_I,sign_sq,mul_one]
  rw [linkAt,linkAt,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hx,
    h.skew i _ (nbr_ne i a).symm,neg_mul,mul_assoc,← mul_assoc (U i),
    (h.unit _).2,one_mul,neg_smul,one_smul,neg_neg]

omit [NeZero L] in
theorem link_clifford (h : Legs U) (hL : 2 ≤ L) (i : Site L) :
    EdgeClifford (linkAt U i) := by
  constructor
  · intro a
    rw [link_mul h]
    exact (h.unit _).1
  intro a b hab
  rw [link_mul h,link_mul h,h.skew _ _ ((nbr_inj hL i).ne hab)]

end Wick
end Kitaev
