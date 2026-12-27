module

public import Chiral.NodeCover

/-!
# The four output packets and their size from the cone count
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

def color (i : Pin L) : Bool := Sum.elim (fun _ => false) (fun _ => true) i
def px (k : Gauge L) (i : Pin L) := eigenphase k false (Patch.cell i).1
def py (k : Gauge L) (i : Pin L) := eigenphase k true (Patch.cell i).2
def label (k : Gauge L) (x₀ y₀ : ℝ) (i : Pin L) := sideOf x₀ y₀ (px k i) (py k i)
def hot (k : Gauge L) (x y κ t : ℝ) (i : Pin L) := bandHalf k x y κ (Patch.cell i) ≤ 8*t
instance (k : Gauge L) (x y κ t : ℝ) (i : Pin L) : Decidable (hot k x y κ t i) :=
  inferInstanceAs (Decidable (_ ≤ (8:ℝ)*t))

def packet (k : Gauge L) (x y κ t x₀ y₀ : ℝ) (a b : Bool) (p : Cell L) (i : Pin L) :=
  if hot k x y κ t i ∧ label k x₀ y₀ i = a ∧ color i = b then
    star (wave p (Patch.cell i)/(L:ℂ)) else 0

theorem packet_entry (k : Gauge L) (x y κ t x₀ y₀ : ℝ) (a b : Bool) (p : Cell L) (i : Pin L) :
    ‖packet k x y κ t x₀ y₀ a b p i‖^2 ≤
      ((L:ℝ)^2)⁻¹ * disk t (bandHalf k x y κ (Patch.cell i)) := by
  unfold packet hot disk
  split
  next he => rw [ite_eq_left he.1,norm_star,norm_div,wave_norm,Complex.norm_natCast,one_div,inv_pow,mul_one]
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
  split <;> positivity

theorem packet_norm (hx : Near x) (hy : Near y) (ht : 0 < t) (hu : t ≤ 1)
    (hL : 1 ≤ L*t) (k : Gauge L) (κ x₀ y₀ : ℝ) (a b : Bool) (p : Cell L) :
    length (packet k x y κ t x₀ y₀ a b p) ≤ 3000000*t := by
  apply length_bound (by positivity)
  apply (Finset.sum_le_sum fun i _ => packet_entry k x y κ t x₀ y₀ a b p i).trans
  rw [Fintype.sum_sum_type]
  simp only [Patch.cell,Sum.elim_inl,Sum.elim_inr,id_eq,← Finset.mul_sum]
  have hh := disk_density hx hy ht hu hL k κ
  apply (add_le_add hh hh).trans
  rw [mul_pow]
  norm_num
  linarith only [sq_nonneg t]

theorem label_bound (hx : Near x₀) (hy : Near y₀) (he : |x₀-x|+|y₀-y| ≤ ε)
    (hi : hot k x y κ t i) (ha : label k x₀ y₀ i = a) :
    ‖px k i - (apex x₀ y₀ a).1‖ ≤ 20*(8*t+ε) ∧
    ‖py k i - (apex x₀ y₀ a).2‖ ≤ 20*(8*t+ε) :=
  near_both hx hy (eigenphase_unit _ _ _) (eigenphase_unit _ _ _) ha
    (modified_cone (eigenphase_unit _ _ _) (eigenphase_unit _ _ _) hi he)

end Soft
end Kitaev
