module

public import Chiral.EvenShape
public import Chiral.RouteRamp

/-!
# Uniform local bounds for the four elementary insertions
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

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

variable {α β γ : Kind} {o : Cell L}

def Weak (J : ℝ) (h : Triple) (u : ℝ) := |J| ≤ u ∧ ∀ a, |h a| ≤ u

theorem Weak.nn (hu : Weak J h u) : 0 ≤ u := (abs_nonneg J).trans hu.1

theorem Weak.charge (hu : Weak J h u) (α : Kind) : |coeff J h α| ≤ u := by
  cases α with
  | none => exact hu.1
  | some a => simpa only [coeff,abs_neg] using hu.2 a

theorem Weak.product (hu : Weak J h u) : |Coupled.product h| ≤ u^3 := by
  rw [Coupled.product,abs_mul,abs_mul,pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (hu.2 _) (hu.2 _) (abs_nonneg _) hu.nn) (hu.2 _)
    (abs_nonneg _) (mul_nonneg hu.nn hu.nn)

theorem _root_.Kitaev.Propagation.Piece.real (hx : Piece i r X d) (u : ℝ) :
    Piece i r (u • X) (|u| * d) := by
  simpa only [Complex.coe_smul] using hx.scale u

theorem _root_.Kitaev.Propagation.Piece.recenter (hx : Piece i r X d) (hi : rad j.1 i.1+r ≤ n) :
    Piece j n X d := ⟨hx.loc.move hi,hx.size⟩

theorem sum_piece {ι : Type} {S : Finset ι} {F : ι → Obs L}
    (hh : ∀ a ∈ S, Piece i r (F a) d) :
    Piece i r (∑ a ∈ S, F a) ((S.card:ℝ)*d) := by
  refine ⟨fun _ hj b => Commute.sum_left _ _ _ fun a ha => (hh a ha).loc _ hj b,?_⟩
  apply (norm_sum_le _ _).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (fun a ha => (hh a ha).size))

theorem other_piece (i : Site L) : Piece i 1 (otherArms i) 9 := by
  have hp (a b : Axis) : Piece i 1
      (if a = b then 0 else Kitaev.pair (i,nbr i a) b) 1 := by
    split
    · exact ⟨fun _ _ _ => Commute.zero_left _,by norm_num⟩
    exact ((Piece.single (i := i) (r := 1) i b (by simp)).mul
      (Piece.single (nbr i a) b (neighbor_rad _ _))).mono (by norm_num)
  apply (Piece.sum fun a => Piece.sum (hp a)).mono
  norm_num [Axis]

theorem unit_piece (i : Site L) (α : Kind) : Piece i 1 (unitSeed i α) 9 := by
  cases α with
  | none => exact other_piece _
  | some a => exact (ends_piece _ _).mono (by norm_num)

theorem sprout_piece (t : View) (α : Kind) :
    Piece (t.center,t.flip) 9 (sprout α t) 3000 :=
  ((unit_piece (t.center,t.flip) α).recenter (by simp)).mono (by norm_num)

theorem spread_piece (t : View) (α : Kind) (ht : 16 < t.side) :
    Piece (t.center,t.flip) 9 (spread α t) 3000 := by
  have hp (r : Tile) (hr : r ∈ box 8) :
      Piece (t.center,t.flip) 9 (unitSeed (t.site (r,false)) α) 9 := by
    apply (unit_piece _ _).recenter
    change rad t.center (t.point r) + 1 ≤ 9
    have hh := (mem_box r).mp hr
    rw [t.radius (r := 8) ht hh]
    omega
  apply (sum_piece hp).mono
  apply (mul_le_mul_of_nonneg_right (box_card 8) (by norm_num : (0:ℝ) ≤ 9)).trans
  norm_num

end PlaneSpin
end Kitaev
