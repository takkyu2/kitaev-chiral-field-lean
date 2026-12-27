module

public import Chiral.Packet

/-!
# The two signed cyclic measures of a spin bond
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

def channel (s : Bool) (k : Cell L) : ℂ :=
  if s then (1-weightV k)/2 else (1+weightV k)/2

def source (s : Bool) (p : ℝ → ℝ) (k : Cell L) : ℂ :=
  (p (energyFrac k):ℂ) * channel s k

def density (s : Bool) (x : ℝ) : ℝ := if s then (1-x)/2 else (1+x)/2

def mass (s : Bool) (k : Cell L) : ℝ :=
  if amplitude k ≠ 0 then density s (energyFrac k) else 0

def product (L : ℕ) [NeZero L] (s : Bool) (p q : ℝ → ℝ) : ℝ :=
  meanCell (fun k : Cell L => p (energyFrac k) * q (energyFrac k) * mass s k)

theorem rho_base (a : Axis) (k : Cell L) : rho (rebase a k) = rho k := by
  rw [rho,rho,amp_rebase,norm_mul,norm_star,wave_norm,mul_one]

theorem frac_base (a : Axis) (k : Cell L) : energyFrac (rebase a k) = energyFrac k := by
  change rho _ / 3 = rho k / 3
  rw [rho_base]

theorem unit_sum (k : Cell L) :
    ∑ a : Axis, unitPhase (rebase a k) = 3*(energyFrac k:ℂ) := by
  simp only [unitPhase,rho_base,← Finset.sum_div,amp_square]
  have hx : bandSq k = rho k ^ 2 := rfl
  rw [hx,Complex.ofReal_pow,show energyFrac k = rho k / 3 from rfl,
    Complex.ofReal_div,Complex.ofReal_ofNat,sq,mul_div_cancel₀ _ (by norm_num : (3:ℂ) ≠ 0)]
  by_cases hh : (rho k:ℂ) = 0
  · simp [hh]
  exact mul_div_cancel_right₀ _ hh

def trim (k : Cell L) (x : ℂ) := if amplitude k ≠ 0 then x else 0

theorem channel_sum (k : Cell L) (s u : Bool) :
    ∑ a : Axis, trim (rebase a k)
      (star (channel s (rebase a k)) * channel u (rebase a k)) =
      if s = u then 3 * (mass s k:ℂ) else 0 := by
  by_cases hk : amplitude k = 0
  · simp [trim,mass,amp_rebase,hk]
  have he (a : Axis) : amplitude (rebase a k) ≠ 0 := by
    rw [← norm_ne_zero_iff]
    exact (show rho (rebase a k) ≠ 0 by rw [rho_base]; simpa [rho] using hk)
  have hs := unit_sum k
  have hv := congrArg star hs
  rw [star_sum,star_mul,star_ofNat,show star (energyFrac k:ℂ) = (energyFrac k:ℂ) by simp] at hv
  simp only [Fin.sum_univ_three] at hs hv
  have vt := congrArg₂ (· + ·) (congrArg₂ (· + ·) (unit_cancel (he 0)) (unit_cancel (he 1))) (unit_cancel (he 2))
  cases s <;> cases u <;>
    simp only [Fin.sum_univ_three,trim,he,ne_eq,not_false_eq_true,ite_true,ite_false,
      Bool.true_eq_false,Bool.false_eq_true,channel,weightV,star_div₀,star_add,star_sub,
      star_star,star_ofNat,star_one,mass,hk,density,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
  · linear_combination (hs+hv+vt)/4
  · linear_combination (hs-hv-vt)/4
  · linear_combination (-hs+hv-vt)/4
  · linear_combination (-hs-hv+vt)/4

end Bath

end Defect
end Kitaev
