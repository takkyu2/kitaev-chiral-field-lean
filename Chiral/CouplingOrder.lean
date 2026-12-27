module

public import Chiral.Carry

/-!
# Tracking the microscopic coupling separately from radii and volume
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

open Real
variable {v g b : ℝ} {F : Frame (Space L)}

variable {f g₁ : ℕ → ℝ} {a c : ℝ}

variable {U : Obs L} {n m : ℕ}

def Order (A : Obs L) (f : ℕ → ℝ) (b : ℝ) (n : ℕ) :=
  Rapid A (fun p => f p * b^n)

theorem Order.norm (h : Order A f b n) :
    ‖A‖ ≤ (L:ℝ)^2 * (f 0 * b^n) := Rapid.norm h

theorem Order.add (h : Order A f b n) (k : Order B g₁ b n) :
    Order (A+B) (f+g₁) b n :=
  (Rapid.add h k).mono (fun _ => by rw [Pi.add_apply,add_mul])

theorem Order.sub (h : Order A f b n) (k : Order B g₁ b n) :
    Order (A-B) (f+g₁) b n :=
  (Rapid.sub h k).mono (fun _ => by rw [Pi.add_apply,add_mul])

theorem Order.scale (h : Order A f b n) (z : ℝ) :
    Order (z • A) (fun p => |z| * f p) b n :=
  (Rapid.scale h z).mono (fun _ => by rw [mul_assoc])

theorem Order.comm (h : Order A f b n) (k : Order B g₁ b m) :
    Order (bracket A B) (commuteCost f g₁) b (n+m) :=
  (Rapid.comm h k).mono fun p => le_of_eq (by unfold commuteCost; rw [pow_add]; ring)

theorem Order.tail (hu : star U = -U) (h : Rapid U g₁) (k : Order A f b n) (j : ℕ) :
    Order (Frequency.tail U A j) (duration g₁ f) b n :=
  (h.remainder hu k j).mono fun p =>
    le_of_eq (by unfold duration carried collect; ring)

def localCost (r p : ℕ) := ((r:ℝ)+1)^p
def filtered (v g : ℝ) (r n : ℕ) := collect (filterCost v g r n)

theorem Layer.first (h : Layer A r b) : Order A (localCost r) b 1 :=
  h.rapid.mono fun _ => le_of_eq (by unfold localCost; ring)

theorem filtered_nn (hv : 0 ≤ v) (hg : 0 < g) (r n p : ℕ) : 0 ≤ filtered v g r n p :=
  mul_nonneg (by positivity) (add_nonneg (filterCost_nn hv hg _ _ _)
    (mul_nonneg (by norm_num) (filterCost_nn hv hg _ _ _)))

theorem Layer.first_filters (ha : A.IsHermitian) (hv : Speed A 1 v) (ht : Diagonalizes A F)
    (hg : 0 < g) (h : Layer V s b) (hb : b ≤ 1) :
    Order (Frequency.channel A F g V) (filtered v g s 0) b 1 ∧
    Order (Frequency.generator A F g V) (filtered v g s 1) b 1 ∧
    Rapid (Frequency.generator A F g V) (filtered v g s 1) := by
  have hd := h.channel ha hv ht hg
  have hu := h.generator ha hv ht hg
  exact ⟨hd.mono (fun _ => by rw [pow_one]; exact le_rfl),
    hu.mono (fun _ => by rw [pow_one]; exact le_rfl),
    hu.mono (fun p => mul_le_of_le_one_right (filtered_nn hv.nonneg hg s 1 p) hb)⟩

end Propagation
end Kitaev
