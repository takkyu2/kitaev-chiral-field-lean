module

public import Chiral.ObservedLocal
public import Chiral.FixedDelta

/-!
# Two-coupling estimates for the elementary factors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

variable {J K : Obs L} {a₀ b₀ t t' δ : ℝ}

structure Linked (p : Cell L) (n : ℕ) (δ : ℝ) (X Y : Obs L) (c d : ℝ) : Prop where
  left : Envelope p n X c 1
  right : Envelope p n Y c 1
  change : Envelope p n (X-Y) (d*δ) 1

theorem Linked.same (h : Envelope p n X c 1) (δ : ℝ) : Linked p n δ X X c 0 :=
  ⟨h,h,by rw [sub_self,zero_mul]; exact Envelope.zero _ _ _⟩

theorem Linked.add (h : Linked p n δ X Y c d) (k : Linked p n δ Z T u v) :
    Linked p n δ (X+Z) (Y+T) (c+u) (d+v) :=
  ⟨h.left.add k.left,h.right.add k.right,by
    rw [add_sub_add_comm,add_mul]; exact h.change.add k.change⟩

theorem Linked.real (h : Linked p n δ X Y c d) (e : ℝ) :
    Linked p n δ (e • X) (e • Y) (|e| * c) (|e| * d) :=
  ⟨h.left.real e,h.right.real e,by rw [← smul_sub,mul_assoc]; exact h.change.real e⟩

theorem Linked.comm (h : Linked p n δ X Y c d) (k : Linked p n δ Z T u v) :
    Linked p n δ (bracket X Z) (bracket Y T) (8*c*u) (8*d*u+8*c*v) := by
  refine ⟨h.left.comm k.left zero_le_one,h.right.comm k.right zero_le_one,?_⟩
  rw [show bracket X Z-bracket Y T = bracket (X-Y) Z+bracket Y (Z-T) by
    simp only [bracket,sub_mul,mul_sub]; abel,
    show (8*d*u+8*c*v)*δ = 8*(d*δ)*u+8*c*(v*δ) by ring]
  exact (h.change.comm k.left zero_le_one).add (h.right.comm k.change zero_le_one)

def shiftBill (w : ℝ) (r n j : ℕ) (d : ℝ) := motionFee w n j (unfiltered r (n+4) d)*2

theorem linked_filters (hx : Near x) (hy : Near y) (ha : Near a₀) (hb : Near b₀)
    (hw : 0 < w) (h : Piece i r X d) (n : ℕ) :
    Linked i.1 n (stepSize x y a₀ b₀) (slow x y w X) (slow a₀ b₀ w X)
      (slowBill w r n d) (shiftBill w r n 1 d) ∧
    Linked i.1 n (stepSize x y a₀ b₀) (tilt x y w X) (tilt a₀ b₀ w X)
      (tiltBill w r n d) (shiftBill w r n 2 d) := by
  have he := filter_change (static_all x y L) (bare_speed hx hy L) (chosen_diag x y L)
    (static_all a₀ b₀ L) (bare_speed ha hb L) (chosen_diag a₀ b₀ L)
    (change_small L x y a₀ b₀ (n+4)) (n := n) (fixed_piece h (n+4)) hw
  exact ⟨⟨slow_env hx hy hw h n,slow_env ha hb hw h n,by rw [shiftBill,mul_assoc]; exact he.1⟩,
    ⟨tilt_env hx hy hw h n,tilt_env ha hb hw h n,by rw [shiftBill,mul_assoc]; exact he.2⟩⟩

end PlaneSpin
end Kitaev
