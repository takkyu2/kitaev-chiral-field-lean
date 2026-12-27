module

public import Chiral.ConeDensity
public import Chiral.Packed

/-!
# Locating both coordinates in the same cone even with shifted exchanges
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

def apex (x y : ℝ) (a : Bool) := if a then negNode x y else posNode x y
def sideOf (x y : ℝ) (z w : ℂ) : Bool :=
  if ‖z-node x y‖ ≤ 10*‖f x y z w‖ then false else true

theorem apex_spec (hx : Near x) (hy : Near y) (a : Bool) :
    ‖(apex x y a).1‖ = 1 ∧ ‖(apex x y a).2‖ = 1 ∧
      f x y (apex x y a).1 (apex x y a).2 = 0 := by
  have hn := congrArg star (node_zero hx hy)
  rw [← f_star,star_star,star_zero] at hn
  cases a
  · exact ⟨norm_node hx hy,(norm_star _).trans (norm_node hy hx),node_zero hx hy⟩
  exact ⟨(norm_star _).trans (norm_node hx hy),norm_node hy hx,hn⟩

theorem other_leg (hx : Near x) (hy : Near y) (hn : f x y α β = 0)
    (he : ‖z-α‖ ≤ 10*‖f x y z w‖) : ‖w-β‖ ≤ 20*‖f x y z w‖ := by
  have hh : (y:ℂ)*(w-β) = f x y z w - (x:ℂ)*(z-α) := by
    unfold f at *
    linear_combination -hn
  have hv := (congrArg norm hh).le.trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hx.pos,abs_of_pos hy.pos] at hv
  linarith only [hv,he,mul_le_mul_of_nonneg_right hx.2 (norm_nonneg (z-α)),
    mul_le_mul_of_nonneg_right hy.1 (norm_nonneg (w-β)),norm_nonneg (f x y z w)]

theorem near_both (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hs : sideOf x y z w = a) (ht : ‖f x y z w‖ ≤ t) :
    ‖z-(apex x y a).1‖ ≤ 20*t ∧ ‖w-(apex x y a).2‖ ≤ 20*t := by
  have he : ‖z-(apex x y a).1‖ ≤ 10*‖f x y z w‖ := by
    subst a
    unfold sideOf
    split
    next h => exact h
    next h => exact (near_node hx hy hz hw).resolve_left h
  constructor
  · linarith [norm_nonneg (f x y z w)]
  exact (other_leg hx hy (apex_spec hx hy a).2.2 he).trans (by gcongr)

theorem modified_cone (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hd : delta x y κ z w ≤ 8*t) (he : |x₀-x|+|y₀-y| ≤ ε) :
    ‖f x₀ y₀ z w‖ ≤ 8*t+ε := by
  have hv : ‖f x y z w‖ ≤ delta x y κ z w := by
    have hh := delta_sq x y κ z w
    nlinarith only [hh,sq_nonneg (2*κ*S z w),delta_nn x y κ z w,norm_nonneg (f x y z w)]
  have hh : f x₀ y₀ z w = f x y z w + ((↑(x₀-x):ℂ)*z+(↑(y₀-y):ℂ)*w) := by
    simp only [f,Complex.ofReal_sub]; ring
  rw [hh]
  apply (norm_add_le _ _).trans
  refine add_le_add (hv.trans hd) ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_mul,hz,hw,mul_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact he

end Soft
end Kitaev
