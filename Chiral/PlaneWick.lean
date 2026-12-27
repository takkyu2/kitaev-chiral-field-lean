module

public import Chiral.PlaneWord
public import Chiral.PlaneDegree

/-!
# Common limits for mixed vacuum expectations of arbitrary degree
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

theorem slide (x : Key) (a b : List Token)
    (h : ∀ w : List Token, w.length ≤ a.length + b.length → HasLimit (expect (word w))) :
    HasLimit (expect (word a * letter (true,x) * word b)) := by
  induction b generalizing a with
  | nil =>
    apply identical (constant 0)
    filter_upwards with p
    rw [word,mul_one]
    exact (drop_right x (word a) p).symm
  | cons q b ih =>
    have hs := ih (a++[q]) (by
      intro w hw
      apply h
      simp only [List.length_append,List.length_cons,List.length_nil] at hw ⊢
      omega)
    have hu := h (a++b) (by simp)
    apply identical (((contracted x q).mul hu).sub hs)
    exact Eventually.of_forall fun p => (leap x q a b p).symm

theorem word_limit (w : List Token) : HasLimit (expect (word w)) := by
  suffices ∀ n : ℕ, ∀ w : List Token, w.length ≤ n → HasLimit (expect (word w)) from
    this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    have he := List.eq_nil_of_length_eq_zero (by omega : w.length = 0)
    subst w
    apply identical (constant (1:ℂ))
    exact Eventually.of_forall fun p => (mean_one (state p)).symm
  | succ n ih =>
    intro w hw
    cases w with
    | nil =>
      apply identical (constant (1:ℂ))
      exact Eventually.of_forall fun p => (mean_one (state p)).symm
    | cons q b =>
      rcases q with ⟨_|_,x⟩
      · apply identical (constant 0)
        exact Eventually.of_forall fun p => (drop_left x (word b) p).symm
      rw [word]
      have hg := slide x [] b (by
        intro v hv
        apply ih v
        simp only [List.length_nil,List.length_cons] at hv hw
        omega)
      rwa [word,one_mul] at hg

theorem expect_add (X Y : Field) (p : Point) :
    expect (X+Y) p = expect X p + expect Y p := Kitaev.mean_add _ _ _

theorem expect_smul (z : ℂ) (X : Field) (p : Point) :
    expect (z • X) p = z * expect X p := Kitaev.mean_smul _ _ _

theorem expect_Q (X : Field) (p : Point) : expect (X*Q) p = expect X p := by
  simp only [expect,Pi.mul_apply]
  rw [mean_comm (R p),mean_comm (R p),mean,mean,mul_assoc,qmean]

theorem Span.limit {X : Field} {n : ℕ} {r : ℝ} (h : Span n X r) (w : List Token) :
    HasLimit (expect (word w * X)) := by
  induction h generalizing w with
  | vac =>
    apply identical (word_limit w)
    exact Eventually.of_forall fun p => (expect_Q _ p).symm
  | pad _ ih | widen _ _ ih => exact ih _
  | cons q _ ih => rw [← mul_assoc,← word_snoc]; exact ih _
  | @add _ X Y _ _ _ _ ih ik =>
    rw [mul_add]
    apply identical ((ih w).add (ik w))
    exact Eventually.of_forall fun p => (expect_add _ _ p).symm
  | scale z _ ih =>
    rw [mul_smul_comm]
    apply identical ((constant z).mul (ih w))
    exact Eventually.of_forall fun p => (expect_smul _ _ p).symm

end Plane

end Defect
end Kitaev
