module

public import Chiral.PlanPowers
public import Chiral.PlanTime

/-!
# A summable relative bound and a quadratic estimate at each step
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft
open scoped MatrixOrder

variable {L N n l j k : ℕ} {a b c x y κ : ℝ}

variable (P : Plan) (h : Base N)

namespace Plan
def xout (N j : ℕ) := power N (P.total j-4)
def zout (N j : ℕ) := power N (P.error j-4)
def errTerm (N j : ℕ) :=
  newError N (P.energy N (j+1)) (P.weight N j) (P.radius N (j+1))

include h

theorem square_bound (hj : j ≤ P.last) :
    Cost N (P.errTerm N j) (P.error (j+1)-4) := by
  have h₁ := (h.fixed (a := 12) (by norm_num) (by norm_num)).mul (h.self.pow 4)
  have h₂ := (h.fixed (a := 2) (by norm_num) (by norm_num)).mul (h.exact (P.total j))
  have he := ((h₁.mul ((P.box_rate h (j+1)).pow 2)).mul (h₂.pow 2)).div (P.cutoff (j+1))
  apply he.up
  have := P.square hj
  omega

theorem speed_bound (hj : j ≤ P.last) :
    (P.radius N (j+1):ℝ)^2*((N:ℝ)*(6*(N:ℝ)*(P.weight N j))) ≤ P.energy N (j+1) := by
  have h₁ := ((h.fixed (a := 6) (by norm_num) (by norm_num)).mul h.self).mul (h.exact (P.total j))
  apply (((P.box_rate h (j+1)).pow 2).mul (h.self.mul h₁)).weaken
  have := P.speed hj
  omega

theorem relative_bound (hj : j ≤ P.last) :
    lossFactor (2*(6*(N:ℝ)*P.weight N j)) (P.energy N (j+1)) (N^ballast (j+1)) ≤
      power N (-(P.T:ℤ)) := by
  have ht := h.fixed (a := 2) (by norm_num) (by norm_num)
  have h₁ := ht.mul (((h.fixed (a := 6) (by norm_num) (by norm_num)).mul h.self).mul
    (h.exact (P.total j)))
  have h₂ := ((h.fixed (a := 10^12) (by norm_num) (by norm_num)).mul h₁).mul
    ((h.exponent (ballast (j+1))).pow 22)
  apply (ht.mul (h₂.div_pow (P.cutoff (j+1)) 3)).weaken
  have := P.gain hj
  omega

theorem output_bound (hj : j ≤ P.last) :
    2*((N:ℝ)*P.xout N (j+1))+(2*((N:ℝ)*P.zout N (j+1))+P.errTerm N j) ≤
      P.weight N (j+1) ∧
    2*((N:ℝ)*P.zout N (j+1))+P.errTerm N j ≤ P.rest N (j+1) := by
  have hh := h.fixed (a := 2) (by norm_num) (by norm_num)
  have hx := hh.mul (h.self.mul (h.exact (P.total (j+1)-4)))
  have hz := hh.mul (h.self.mul (h.exact (P.error (j+1)-4)))
  have hv := hz.add (P.square_bound h hj)
  have he : P.error (j+1) ≤ P.total (j+1) := le_max_right _ _
  exact ⟨(hx.add hv).weaken (by omega),hv.weaken (by omega)⟩

theorem pieces (j : ℕ) : P.xout N (j+1)+P.zout N (j+1) ≤ P.weight N j := by
  have hh := P.decline j
  have he : P.error (j+1) ≤ P.total (j+1) := le_max_right _ _
  exact ((h.exact (P.total (j+1)-4)).add (h.exact (P.error (j+1)-4))).weaken (by omega)

end Plan

end Schedule
end Kitaev
