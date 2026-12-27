module

public import Chiral.NodeMotion

/-!
# A real three-cell average removes equal-cone waves
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

def mix (x y : ℝ) := (4*height x y ^ 2)⁻¹

theorem mix_eq (hx : Near x) (hy : Near y) : mix x y * (4*height x y ^ 2) = 1 := by
  have : 0 < height x y := by linarith [height_lower hx hy]
  exact inv_mul_cancel₀ (by positivity)

theorem mix_bounds (hx : Near x) (hy : Near y) : 0 ≤ mix x y ∧ mix x y ≤ 1 := by
  unfold mix
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [height_lower hx hy])⟩

def blur (x y : ℝ) (A : Family) : Family :=
  A + (mix x y : ℂ) • (relocate (shift 0) A + relocate (-(shift 0)) A - (A+A))

theorem tone_pair (hx : Near x) (hy : Near y) (e f : Bool) :
    tone x y e (shift 0)*tone x y f (shift 0) +
    tone x y e (-(shift 0))*tone x y f (-(shift 0)) =
      if e = f then 2 - (4:ℂ)*(height x y:ℂ)^2 else 2 := by
  rw [tone_neg hx hy,tone_neg hx hy]
  have ha := (tone_shift hx hy false).1
  have hb := (tone_shift hx hy true).1
  have hv := height_sq hx hy
  cases e <;> cases f <;>
    apply Complex.ext <;> simp [ha,hb,Soft.apex,posNode,negNode,Complex.mul_re,Complex.mul_im,
      sq] <;> nlinarith only [hv]

def opposite (M : Table) : Table := fun e l f h => if e = f then 0 else M e l f h

theorem Sound.blur (hA : Sound x y A M) (hx : Near x) (hy : Near y) (hV : Localized A 6 d) :
    Sound x y (PlaneSpin.blur x y A) (opposite M) := by
  have he := hA.add ((((hA.relocate hx hy hV (shift 0)).add
    (hA.relocate hx hy hV (-(shift 0)))).sub (hA.add hA)).smul (mix x y))
  unfold PlaneSpin.blur
  convert he using 1
  funext e l f h
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← add_mul,opposite]
  rw [tone_pair hx hy]
  split
  · have hu : (mix x y:ℂ)*(4*(height x y:ℂ)^2) = 1 := by exact_mod_cast mix_eq hx hy
    linear_combination M e l f h * hu
  ring

end PlaneSpin
end Kitaev
