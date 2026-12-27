module

public import Chiral.BerryMap

/-!
# Trace formula for the angular Berry curvature
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real Bloch
open scoped MatrixOrder

def herm (a b c d : ℝ) : Op (Fin 2) :=
  !![↑a,↑c-↑d*Complex.I;↑c+↑d*Complex.I,↑b]

variable {g : Scalar} {p : Coord} {V : ℂ → ℂ → Op (Fin 2)}

theorem D_real (hg : DifferentiableAt ℝ g p) (v : Coord) :
    fderiv ℝ (fun p => (g p : ℂ)) p v = (D v g p : ℂ) := by
  have h : HasFDerivAt (fun p => (g p : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ g p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hg.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem diff_real (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun p => (g p : ℂ)) p :=
  Complex.ofRealCLM.differentiableAt.comp p hg

theorem herm_deriv {a b c d : Scalar} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (hc : DifferentiableAt ℝ c p)
    (hd : DifferentiableAt ℝ d p) (v : Coord) :
    (Matrix.of fun i j => fderiv ℝ (fun z => herm (a z) (b z) (c z) (d z) i j) p v) =
    herm (D v a p) (D v b p) (D v c p) (D v d p) := by
  have hi : DifferentiableAt ℝ (fun _ : Coord => Complex.I) p := differentiableAt_const _
  have hm : DifferentiableAt ℝ (fun z => (d z : ℂ)*Complex.I) p := (diff_real hd).mul hi
  ext i j
  fin_cases i <;> fin_cases j
  · exact D_real ha v
  · change fderiv ℝ (fun z => (c z : ℂ) - (d z : ℂ)*Complex.I) p v =
      (D v c p : ℂ) - (D v d p : ℂ)*Complex.I
    rw [fderiv_fun_sub (diff_real hc) hm,
      fderiv_fun_mul (diff_real hd) hi]
    simp [D_real hc,D_real hd,mul_comm]
  · change fderiv ℝ (fun z => (c z : ℂ) + (d z : ℂ)*Complex.I) p v =
      (D v c p : ℂ) + (D v d p : ℂ)*Complex.I
    rw [fderiv_fun_add (diff_real hc) hm,
      fderiv_fun_mul (diff_real hd) hi]
    simp [D_real hc,D_real hd,mul_comm]
  exact D_real hb v

set_option maxHeartbeats 600000 in
theorem trace_identity (a c d h i j k m n : ℝ) :
    let P := herm a (1-a) c d
    let X := herm h (-h) i j
    let Y := herm k (-k) m n
    (Matrix.trace (P * (X*Y - Y*X))).im =
      2*(2*a-1)*(i*n-j*m) - 4*(h*(c*n-d*m) - k*(c*j-d*i)) := by
  simp [herm,Matrix.trace,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

namespace MapData
variable (q : MapData)

def Represents (V : ℂ → ℂ → Op (Fin 2)) :=
  ∀ p : Coord, angles V p = herm (q.a p) (1-q.a p) (q.c p) (q.d p)

theorem angle_deriv (h : q.Represents V) (v p : Coord) :
    angleDeriv V v p = herm (D v q.a p) (-D v q.a p) (D v q.c p) (D v q.d p) := by
  have h₁ : DifferentiableAt ℝ (1 : Scalar) p := differentiableAt_const 1
  have ht := herm_deriv (q.diff_a p) (h₁.sub (q.diff_a p)) (q.diff_c p) (q.diff_d p) v
  rw [D_sub h₁ (q.diff_a p),D_one,zero_sub] at ht
  unfold angleDeriv
  have he : angles V = fun p => herm (q.a p) (1-q.a p) (q.c p) (q.d p) := funext h
  rw [he]
  exact ht

theorem curvature_eq (h : q.Represents V) : curvature V = q.F := by
  funext p
  unfold curvature
  rw [q.angle_deriv h,q.angle_deriv h,h p]
  exact trace_identity _ _ _ _ _ _ _ _ _

theorem berry_eq (h : q.Represents V) :
    berry V = areaInt q.F (-π) π / (2*π) := by
  rw [berry,q.curvature_eq h]
  rfl

end MapData

end Berry
end Kitaev
