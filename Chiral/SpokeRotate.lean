module

public import Chiral.SpokeProjection
public import Chiral.SpokeDual

/-!
# Integer rotation of any trial column, tested against an exact ket
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Grid Wick Majorana Bath Bath.Col
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

variable {v : Bool → Family} {x y z : Col}

/-- Multiply the coefficient of a word by one factor −1/2 for each transverse
    orbital. Exact divisibility is checked at each leaf. -/
def rotate (m : ℤ) : Col → Col
  | .v k => .v (k/m)
  | .br i l r => .br i (rotate m l) (rotate (m*turn i) r)

def divisible (m : ℤ) : Col → Bool
  | .v k => decide (k = m*(k/m))
  | .br i l r => divisible m l && divisible (m*turn i) r

theorem project_word (hr : State R) (hm : Modes T R P C)
    (h : X * R ∈ emptyRay C a b) {m : ℤ} (hx : divisible m x = true) (v : Bool → Family) :
    gram R 1 X (realize (arm C v b) x) =
      (m:ℝ)*gram R 1 X (realize (arm C v a) (rotate m x)) := by
  induction x generalizing X m with
  | v k =>
    simp only [divisible,decide_eq_true_eq] at hx
    have he : (k:ℝ) = m * ((k/m:ℤ):ℝ) := by exact_mod_cast hx
    rw [rotate,realize,realize,gram_real',gram_real',he,mul_assoc]
  | br i l r il ir =>
    simp only [divisible,Bool.and_eq_true] at hx
    have ht : (turn i:ℝ) ≠ 0 := by unfold turn; split <;> norm_num
    have hw : star (arm C v a i)*X*R ∈ emptyRay C a b := by
      rw [mul_assoc]
      exact empty_adj hm a b _ h
    rw [rotate,realize,realize,gram_add',gram_add',il h hx.1,project_left hr h,
      ir hw hx.2,Int.cast_mul]
    have he (Z : Op d) : gram R 1 X (arm C v a i * Z) =
        gram R 1 (star (arm C v a i) * X) Z := by
      rw [gr_adj,star_star]
    rw [he]
    field_simp

theorem project_metric (hr : State R) (hm : Modes T R P C)
    (h : X * R ∈ emptyRay C a b) (hb : star B = B)
    (hp : Preserves (emptyRay C a b) B)
    (hx : divisible 1 x = true) (v : Bool → Family) :
    gram R B X (ket (arm C v b) x) = gram R 1 X (B * ket (arm C v a) (rotate 1 x)) := by
  have hh : B*X*R ∈ emptyRay C a b := by rw [mul_assoc]; exact hp h
  rw [gram_move,adjoint hb,adjoint hb,ket,ket,gram_real',gram_real',project_word hr hm hh hx,
    Int.cast_one,one_mul]

end Defect.Spokes
end Kitaev
