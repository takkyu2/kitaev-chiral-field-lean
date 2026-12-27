module

public import Chiral.BerryStokes

/-!
# Two complementary charts for a smooth two-band projection
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real
open scoped MatrixOrder

def Seams (a : Scalar) : Prop :=
  (∀ t, a (t,π) = a (t,-π)) ∧ ∀ s, a (π,s) = a (-π,s)

theorem Seams.first {a : Scalar} (h : Seams a) (ha : ContDiff ℝ 2 a) (t : ℝ) :
    D e₁ a (t,π) = D e₁ a (t,-π) := by
  have hd := ha.differentiable (by norm_num)
  rw [← (D₁ (hd (t,π))).deriv,← (D₁ (hd (t,-π))).deriv,funext h.1]

theorem Seams.second {a : Scalar} (h : Seams a) (ha : ContDiff ℝ 2 a) (s : ℝ) :
    D e₂ a (π,s) = D e₂ a (-π,s) := by
  have hd := ha.differentiable (by norm_num)
  rw [← (D₂ (hd (π,s))).deriv,← (D₂ (hd (-π,s))).deriv,funext h.2]

/-- Real coordinates of a smooth projector with lower-left entry c + i d. -/
structure MapData where
  a : Scalar
  c : Scalar
  d : Scalar
  ha : ContDiff ℝ 2 a
  hc : ContDiff ℝ 2 c
  hd : ContDiff ℝ 2 d
  sa : Seams a
  sc : Seams c
  sd : Seams d
  sphere : ∀ p, a p * (1 - a p) = c p * c p + d p * d p

namespace MapData
variable (q : MapData)

def flip : MapData where
  a := 1 - q.a
  c := q.c
  d := -q.d
  ha := contDiff_const.sub q.ha
  hc := q.hc
  hd := q.hd.neg
  sa := ⟨fun t => by simp [q.sa.1 t],fun s => by simp [q.sa.2 s]⟩
  sc := q.sc
  sd := ⟨fun t => by simp [q.sd.1 t],fun s => by simp [q.sd.2 s]⟩
  sphere p := by
    simp only [Pi.sub_apply,Pi.one_apply,Pi.neg_apply,neg_mul_neg,← q.sphere p]
    ring

def W (v : Coord) : Scalar := q.c * D v q.d - q.d * D v q.c
def A (v : Coord) : Scalar := q.W v / q.a
def J (p : Coord) := D e₁ q.c p * D e₂ q.d p - D e₁ q.d p * D e₂ q.c p
def R (p : Coord) := D e₁ q.a p * q.W e₂ p - D e₂ q.a p * q.W e₁ p
def F (p : Coord) := 2*(2*q.a p-1)*q.J p - 4*q.R p

theorem diff_a (p : Coord) : DifferentiableAt ℝ q.a p := q.ha.differentiable (by norm_num) p
theorem diff_c (p : Coord) : DifferentiableAt ℝ q.c p := q.hc.differentiable (by norm_num) p
theorem diff_d (p : Coord) : DifferentiableAt ℝ q.d p := q.hd.differentiable (by norm_num) p

theorem W_def (v p : Coord) :
    q.W v p = q.c p * D v q.d p - q.d p * D v q.c p := rfl

theorem flip_W (v p : Coord) : q.flip.W v p = -q.W v p := by
  simp only [W_def,flip,D_neg,Pi.neg_apply]
  ring

theorem flip_D (v p : Coord) : D v q.flip.a p = -D v q.a p := by
  change D v (1 - q.a) p = _
  rw [D_sub (a := 1) (differentiableAt_const 1) (q.diff_a p),D_one,zero_sub]

theorem flip_F (p : Coord) : q.flip.F p = q.F p := by
  simp only [F,J,R,flip_D,flip_W]
  simp only [flip,D_neg,Pi.sub_apply,Pi.one_apply]
  ring

theorem W_smooth (v : Coord) : ContDiff ℝ 1 (q.W v) :=
  ((q.hc.of_le (by norm_num)).mul (D_smooth q.hd v)).sub
    ((q.hd.of_le (by norm_num)).mul (D_smooth q.hc v))

theorem A_smooth {p : Coord} (h : q.a p ≠ 0) (v : Coord) : ContDiffAt ℝ 1 (q.A v) p :=
  (q.W_smooth v).contDiffAt.div (q.ha.of_le (by norm_num)).contDiffAt h

theorem A₁_period (t : ℝ) : q.A e₁ (t,π) = q.A e₁ (t,-π) := by
  simp only [A,Pi.div_apply,W_def,q.sa.1 t,q.sc.1 t,q.sd.1 t,
    q.sc.first q.hc t,q.sd.first q.hd t]

theorem A₂_period (s : ℝ) : q.A e₂ (π,s) = q.A e₂ (-π,s) := by
  simp only [A,Pi.div_apply,W_def,q.sa.2 s,q.sc.2 s,q.sd.2 s,
    q.sc.second q.hc s,q.sd.second q.hd s]

theorem F_continuous : Continuous q.F := by
  have ha := q.ha.continuous
  have hw (v : Coord) := (q.W_smooth v).continuous
  have h₁ (v : Coord) := (D_smooth q.ha v).continuous
  have h₂ (v : Coord) := (D_smooth q.hc v).continuous
  have h₃ (v : Coord) := (D_smooth q.hd v).continuous
  unfold F J R
  exact ((continuous_const.mul ((continuous_const.mul ha).sub continuous_const)).mul
    (((h₂ _).mul (h₃ _)).sub ((h₃ _).mul (h₂ _)))).sub
      (continuous_const.mul (((h₁ _).mul (hw _)).sub ((h₁ _).mul (hw _))))

end MapData

end Berry
end Kitaev
