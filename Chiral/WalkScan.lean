module

public import Chiral.HalfSeed

/-!
# Integer evaluation of two neighboring complementary walks at each step
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

namespace Scan

structure Step where
  b : ℤ
  c : ℤ
  a : ℤ
  u : ℤ
  v : ℤ

def initial : Step := ⟨1,6,1,1,6⟩

def walkNum (n : ℕ) (s : Step) : ℤ :=
  (17*(n+1:ℤ)*(n+2)+6)*s.c - 72*(n+1:ℤ)^2*s.b

def coeffNum (k n : ℕ) (s : Step) : ℤ := (4*(n:ℤ)-4*k-2)*s.a

def advance (k n : ℕ) (s : Step) : Step :=
  let w := walkNum n s / (n+2:ℤ)^2
  let a := coeffNum k n s / (n+1:ℤ)
  ⟨s.c,w,a,36*s.u+a*s.c,36*s.v+a*w⟩

def exactStep (k n : ℕ) (s t : Step) : Bool :=
  decide (walkNum n s = (n+2:ℤ)^2*t.c) &&
  decide (coeffNum k n s = (n+1:ℤ)*t.a)

def scan (k : ℕ) (done : Step → Bool) : ℕ → ℕ → Step → Bool
  | 0, _, s => done s
  | m+1, n, s =>
    let t := advance k n s
    exactStep k n s t && scan k done m (n+1) t

structure Valid (L : ℕ) [NeZero L] (k n : ℕ) (s : Step) : Prop where
  b : (s.b:ℝ) = walks L n
  c : (s.c:ℝ) = walks L (n+1)
  a : (s.a:ℝ) = 4^n * coeffHalf k n
  u : (s.u:ℝ) = 36^n * seed L k n
  v : (s.v:ℝ) = 9*36^n * shiftSeed L k n

variable {k n m : ℕ} {s : Step}

theorem start (hL : 1 < L) (k : ℕ) : Valid L k 0 initial := by
  obtain ⟨hu,hv⟩ := seed_init k hL
  constructor <;> norm_num [initial,walks_zero,walks_one hL,hu,hv,coeffHalf]

theorem advance_valid (hL : n+2 < L) (h : Valid L k n s)
    (he : exactStep k n s (advance k n s) = true) : Valid L k (n+1) (advance k n s) := by
  simp only [exactStep,Bool.and_eq_true,decide_eq_true_eq] at he
  have hc := congrArg (Int.cast : ℤ → ℝ) he.1
  have ha := congrArg (Int.cast : ℤ → ℝ) he.2
  simp only [walkNum,coeffNum,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,
    Int.cast_natCast,Int.cast_ofNat,Int.cast_one,h.a,h.b,h.c] at hc ha
  have hw : ((advance k n s).c:ℝ) = walks L (n+2) := by
    apply mul_left_cancel₀ (show (n+2:ℝ)^2 ≠ 0 by positivity)
    linarith only [walks_rec hL,hc]
  have hd : ((advance k n s).a:ℝ) = 4^(n+1) * coeffHalf k (n+1) := by
    rw [coeffHalf,mulHalf]
    field_simp
    linear_combination -2*ha
  obtain ⟨hu,hv⟩ := seed_step L k n
  refine ⟨h.c,hw,hd,?_,?_⟩
  · rw [show (advance k n s).u = 36*s.u+(advance k n s).a*s.c by rfl,
      Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,h.u,hd,h.c,hu,
      show (36:ℝ)=4*9 by norm_num,mul_pow,mul_pow]
    field_simp
    ring
  rw [show (advance k n s).v = 36*s.v+(advance k n s).a*(advance k n s).c by rfl,
    Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,h.v,hd,hw,hv,
    show (36:ℝ)=4*9 by norm_num,mul_pow,mul_pow]
  field_simp
  ring

theorem check (hL : n+m+1 < L) (h : Valid L k n s) {done : Step → Bool}
    (he : scan k done m n s = true) :
    ∃ t, Valid L k (n+m) t ∧ done t = true := by
  induction m generalizing s n with
  | zero => exact ⟨s,h,by simpa [scan] using he⟩
  | succ m ih =>
    simp only [scan,Bool.and_eq_true] at he
    rw [show n+(m+1) = n+1+m by omega]
    exact ih (by omega) (advance_valid (by omega) h he.1) he.2

end Scan

end Defect
end Kitaev
