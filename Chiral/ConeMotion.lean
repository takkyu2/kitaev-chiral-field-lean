module

public import Chiral.FixedDelta
public import Chiral.NodeChange

/-!
# A uniform displacement bound at the ordered Dirac points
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

open Scale Propagation
variable {δ c v u' : ℝ}

theorem step_rev (x y a b : ℝ) : stepSize a b x y = stepSize x y a b := by
  rw [stepSize,stepSize,abs_sub_comm a x,abs_sub_comm b y]

theorem step_swap (x y a b : ℝ) : stepSize y x b a = stepSize x y a b := add_comm _ _

theorem symbol_shift (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hn : Bloch.f x y z w = 0) (a b : ℝ) :
    ‖Bloch.f a b z w‖ ≤ stepSize x y a b := by
  have hh : Bloch.f a b z w = Bloch.f x y z w + (↑(a-x):ℂ)*z+(↑(b-y):ℂ)*w := by
    simp only [Bloch.f,Complex.ofReal_sub]; ring
  rw [hh,hn,zero_add]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,hz,hw,mul_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,← step_rev]
  exact le_rfl

theorem node_move (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b) :
    ‖Bloch.node x y - Bloch.node a b‖ ≤ 20*stepSize x y a b := by
  have hz := norm_node hx hy
  have hw := (norm_star _).trans (norm_node hy hx)
  have hu := symbol_shift hz hw (node_zero hx hy) a b
  have hs := step_nn x y a b
  rcases near_node ha hb hz hw with h|h
  · linarith only [h,hu,hs]
  have ht := Complex.abs_im_le_norm (Bloch.node x y-star (Bloch.node a b))
  rw [Complex.sub_im,Complex.star_def,Complex.conj_im,node_im,node_im] at ht
  have he : height x y - -height a b ≤ ‖Bloch.node x y-star (Bloch.node a b)‖ :=
    (le_abs_self _).trans ht
  have hd := norm_sub_le (Bloch.node x y) (Bloch.node a b)
  rw [hz,norm_node ha hb] at hd
  linarith only [hd,he,height_lower hx hy,height_lower ha hb,h,hu]

theorem apex_move (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b) (e : Bool) :
    ‖(Soft.apex x y e).1-(Soft.apex a b e).1‖ ≤ 20*stepSize x y a b ∧
    ‖(Soft.apex x y e).2-(Soft.apex a b e).2‖ ≤ 20*stepSize x y a b := by
  have hu := node_move hx hy ha hb
  have hv := node_move hy hx hb ha
  rw [step_swap] at hv
  cases e <;> simp only [Soft.apex,posNode,negNode,Bool.false_eq_true,ite_false,ite_true,
    ← star_sub,norm_star] <;> exact ⟨hu,hv⟩

theorem strength_move (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b) :
    |Bloch.strength x y-Bloch.strength a b| ≤ 80*stepSize x y a b := by
  rw [← S_node hx hy,← S_node ha hb]
  apply (S_lipschitz (norm_node hx hy) ((norm_star _).trans (norm_node hb ha)) _ _).trans
  have hv := node_move hy hx hb ha
  rw [step_swap] at hv
  rw [← star_sub,norm_star]
  linarith only [node_move hx hy ha hb,hv]

end PlaneSpin
end Kitaev
