module

public import Chiral.SpokeEmpty

/-!
# Exact densities for common and transverse wave packets
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Grid Wick Majorana Bath
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

variable {v : Bool → Family}

/-- The two transverse cross terms have zero contraction with any common
    radial packet. This identity also covers the zeroth moment. -/
theorem weighted_pair (L : ℕ) [NeZero L] (a : Axis) (s : Bool) (p q : ℝ → ℝ) :
    pairing (L := L) (wavelet a s p) (wavelet a s q) =
      (integrate L (.radial s) p q:ℂ) := by
  cases s
  · simp [pairing,wavelet,ray,integrate,meanCell,weightAt,window,apply_ite Complex.ofReal]
  let f (p : ℝ → ℝ) (t : ℝ) := t*p t
  have h := common_pair L a a (f p) q
  have h' := common_pair L a a p (f q)
  rw [← reflected_pair L a a true false] at h'
  rw [← add_zero (pairing _ _),← h,← add_zero (pairing _ _ + _),← h']
  rw [pairing,pairing,pairing,← add_div,← add_div,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,integrate,meanCell,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : amplitude k = 0
  · simp [hk,weightAt]
  have hs : star (armVector a k) * armVector a k = 1 := by
    rw [armVector,weightV,star_star,mul_comm,unit_cancel ((nonzero_base a k).mpr hk)]
  simp only [hk,ne_eq,not_false_eq_true,ite_true,weightAt,window,wavelet,ray,
    Bool.false_eq_true,ite_false,f,star_mul,star_sub,star_one,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.star_def,Complex.conj_ofReal]
  rw [Complex.star_def] at hs
  linear_combination (p (energyFrac k):ℂ)*q (energyFrac k)*hs

theorem branch_car (hm : Modes T R P C) (a : Axis) (s u : Bool) (p q : ℝ → ℝ) :
    anti (star (branch C a s p)) (branch C a u q) =
    if s = u then (integrate L (.radial s) p q:ℂ) • (1:Op d) else 0 := by
  rw [branch,branch,hm.car_make]
  by_cases he : s = u
  · subst u
    rw [ite_eq_left rfl,weighted_pair]
  rw [ite_eq_right he]
  cases s <;> cases u
  · exact (he rfl).elim
  · rw [common_pair,zero_smul]
  · rw [reflected_pair,common_pair,zero_smul]
  exact (he rfl).elim

theorem norm_branch (hm : Modes T R P C) (a : Axis) (s : Bool) (p : ℝ → ℝ) :
    ‖branch C a s p‖ ≤ size L (.radial s) p := by
  apply norm_anti (size_nn _ _ _)
  rw [size_sq,branch_car hm,ite_eq_left rfl]

end Defect.Spokes
end Kitaev
