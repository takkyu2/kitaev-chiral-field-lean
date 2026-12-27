module

public import Chiral.NodeAverage

/-!
# Resolving a complex opposite-cone entry into two real exchanges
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

def pivot (x y : ℝ) := Bloch.center x y * height y x + Bloch.center y x * height x y

def xPart (x y : ℝ) (z : ℂ) :=
  (height y x * z.im - Bloch.center y x * z.re)/(4*pivot x y)
def yPart (x y : ℝ) (z : ℂ) :=
  (height x y * z.im + Bloch.center x y * z.re)/(4*pivot x y)

theorem pivot_bound (hx : Near x) (hy : Near y) : 1 ≤ |4*pivot x y| := by
  have he : y*pivot x y = -height x y := by
    unfold pivot
    linear_combination height x y * centers hx hy - Bloch.center x y * heights hx hy
  have hp : pivot x y ≤ -(1/4) := by
    apply le_of_mul_le_mul_left _ hy.pos
    rw [he]
    linarith [height_lower hx hy,hy.2]
  exact le_trans (by linarith : 1 ≤ -(4*pivot x y)) (neg_le_abs _)

theorem solve (hx : Near x) (hy : Near y) (z : ℂ) :
    (xPart x y z:ℂ)*(4*Complex.I*Bloch.node x y)+
      (yPart x y z:ℂ)*(4*Complex.I*star (Bloch.node y x)) = z := by
  have hp : 4*pivot x y ≠ 0 := abs_pos.mp (by linarith [pivot_bound hx hy])
  have hn := (mul_ne_zero_iff.mp hp).2
  apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re] <;> unfold xPart yPart <;> field_simp <;>
    unfold pivot <;> ring

theorem parts_le (hx : Near x) (hy : Near y) (z : ℂ) :
    |xPart x y z| ≤ 2*‖z‖ ∧ |yPart x y z| ≤ 2*‖z‖ := by
  have h₁ := Complex.abs_im_le_norm z
  have h₂ := Complex.abs_re_le_norm z
  have hv {v w : ℝ} (hv : Near v) (hw : Near w) :
      |height v w*z.im| ≤ ‖z‖ ∧ |Bloch.center v w*z.re| ≤ ‖z‖ := by
    have hh := Complex.abs_im_le_norm (Bloch.node v w)
    have hc := Complex.abs_re_le_norm (Bloch.node v w)
    rw [norm_node hv hw,node_im] at hh
    rw [norm_node hv hw,node_re] at hc
    rw [abs_mul,abs_mul]
    exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hh).trans h₁,
      (mul_le_of_le_one_left (abs_nonneg _) hc).trans h₂⟩
  have hp := pivot_bound hx hy
  rw [xPart,yPart,abs_div,abs_div,div_le_iff₀ (by linarith : 0 < |4*pivot x y|),
    div_le_iff₀ (by linarith : 0 < |4*pivot x y|)]
  have hd := le_mul_of_one_le_right (by positivity : 0 ≤ 2*‖z‖) hp
  constructor
  · apply (abs_sub _ _).trans; linarith [(hv hy hx).1,(hv hy hx).2]
  apply (abs_add_le _ _).trans; linarith [(hv hx hy).1,(hv hx hy).2]

end PlaneSpin
end Kitaev
