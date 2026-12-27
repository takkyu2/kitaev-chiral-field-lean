module

public import Chiral.ModeTriple

/-!
# Implementing the two local derivatives by physical even operators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Majorana Coupled
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d]
variable {L : ℕ} [NeZero L] {i j : Site L} {r : Cell L} {a : Axis} {e : ℝ}
variable {U : Site L → Op d} {C : Op d} {f k : Site L → ℝ}

def arrow (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) := attach (waveSum U f) (U i)
def induce (U : Site L → Op d) (f k : Site L → ℝ) := attach (waveSum U f) (waveSum U k)

theorem even_spoke {A B X : Op d} {s : ℂ} (ha : X*A + A*X = 0)
    (hb : X*B+B*X = (2*s) • (1:Op d)) : evenD X (A*B) = -(s • A) := by
  have he : X*(A*B) - (A*B)*X = -(A*(X*B+B*X)) := by
    rw [← mul_assoc,eq_neg_of_add_eq_zero_left ha,neg_mul,mul_add,mul_assoc,mul_assoc A B]; abel
  rw [evenD,he,hb,Matrix.mul_smul,mul_one,smul_neg,← smul_smul,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem Silent.link (hf : Silent i f) (h : Legs U) (a : Axis) :
    linkAt U i a = (-Complex.I * signAt i) • (arrow U f i * arrow U f (nbr i a)) := by
  rw [linkAt,arrow,arrow,attach_mul (wave_unit h hf.2.1) (spoke_herm h hf.2.2.1)]

theorem Silent.flips (hf : Silent i f) (h : Legs U) (a : Axis) :
    arrow U f i * linkAt U i a * arrow U f i = -linkAt U i a := by
  have ha : arrow U f (nbr i a) * arrow U f i = -(arrow U f i * arrow U f (nbr i a)) := by
    rw [arrow,arrow,attach_mul (wave_unit h hf.2.1) (spoke_herm h (hf.2.2.2 a)),
      attach_mul (wave_unit h hf.2.1) (spoke_herm h hf.2.2.1),h.skew _ _ (nbr_ne _ _)]
  have hs : arrow U f i * arrow U f i = 1 := (spoke_reflect h hf.2.1 hf.2.2.1).sq
  rw [hf.link h,Matrix.mul_smul,Matrix.smul_mul,← mul_assoc,hs,one_mul,ha,smul_neg]

theorem Silent.spread (hf : Silent i f) (h : Legs U) (e : ℝ) :
    arrow U f i * free U e * arrow U f i = free U e + (2:ℂ) • ∑ a, linkAt U i a :=
  hf.1.defect hf.2.1 hf.2.2.1 h e

theorem Drive.acts {u : Axis → ℂ} (hk : Drive i f k u) (hf : Silent i f)
    (h : Legs U) (a : Axis) :
    evenD (induce U f k) (linkAt U i a) = u a • (Complex.I • arrow U f i) := by
  have ht {j : Site L} (hj : f j = 0) := attach_car h (wave_unit h hf.2.1)
    (attach_real h hk.2.2.1) (spoke_herm h hj)
  have ha := ht hf.2.2.1
  rw [hk.2.1,Complex.ofReal_zero,mul_zero,zero_smul] at ha
  have hb := ht (hf.2.2.2 a)
  rw [hf.link h,even_scale,induce,arrow,arrow,even_spoke ha hb,← hk.2.2.2 a]
  module

theorem Drive.wave {u : Axis → ℂ} (hk : Drive i f k u) (hf : Silent i f)
    (h : Legs U) {P : Op d} (hp : P.IsHermitian) (hz : ∀ i, Commute (U i) P)
    (hs : ∑ a, u a = 0) (e : ℝ) :
    Wave (induce U f k) P (free U e) (arrow U f i) (linkAt U i) u :=
  ⟨attach_real h hk.2.2.1,attach_comm hp (wave_commute hz _) (wave_commute hz _),
    hf.1.even hk.1 h e,hk.acts hf h,hs⟩

end Wick
end Kitaev
