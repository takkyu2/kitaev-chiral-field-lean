module

public import Chiral.Regions

/-!
# Finite range layers of a spin interaction
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev


namespace Local
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i j : Site L} {r s : ℕ} {A B : Obs L}

theorem move (ha : Local i r A) (h : rad j.1 i.1 + r ≤ s) : Local j s A := by
  intro k hk
  have ht := rad_triangle j.1 i.1 k.1
  change s < rad j.1 k.1 at hk
  exact ha _ (show r < rad i.1 k.1 by omega)

theorem single (j : Site L) (a : Axis) (h : rad i.1 j.1 ≤ r) : Local i r (σ j a) := by
  intro k hk b
  exact σ_commute (fun he => by subst k; exact Nat.not_le_of_lt hk h) _ _

theorem add (ha : Local i r A) (hb : Local i r B) : Local i r (A+B) :=
  fun _ h a => (ha _ h a).add_left (hb _ h a)

theorem sub (ha : Local i r A) (hb : Local i r B) : Local i r (A-B) :=
  fun _ h a => (ha _ h a).sub_left (hb _ h a)

theorem mul (ha : Local i r A) (hb : Local i r B) : Local i r (A*B) :=
  fun _ h a => (ha _ h a).mul_left (hb _ h a)

theorem comm (ha : Local i r A) (hb : Local i r B) : Local i r (bracket A B) :=
  (ha.mul hb).sub (hb.mul ha)

theorem far (ha : Local i r A) (hb : Local j s B) (h : r+s < rad i.1 j.1) :
    Commute A B := by
  apply disjoint (Propagation.region i.1 r) (Propagation.outside ha)
  intro k hk
  have hm := Propagation.region_mem.mp hk
  have hh := rad_triangle i.1 k.1.1 j.1
  rw [rad_symm k.1.1 j.1] at hh
  exact hb k.1 (show s < rad j.1 k.1.1 by omega) _

end Local

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

variable {b c : ℝ}

structure Piece (i : Site L) (r : ℕ) (A : Obs L) (b : ℝ) : Prop where
  loc : Local i r A
  size : ‖A‖ ≤ b

theorem Piece.nonneg (h : Piece i r A b) : 0 ≤ b := (norm_nonneg _).trans h.size

theorem Piece.mono (h : Piece i r A b) (hbc : b ≤ c) : Piece i r A c :=
  ⟨h.loc,h.size.trans hbc⟩

theorem Piece.add (h : Piece i r A b) (g : Piece i r B c) : Piece i r (A+B) (b+c) :=
  ⟨h.loc.add g.loc,(norm_add_le _ _).trans (add_le_add h.size g.size)⟩

theorem Piece.sub (h : Piece i r A b) (g : Piece i r B c) : Piece i r (A-B) (b+c) :=
  ⟨h.loc.sub g.loc,(norm_sub_le _ _).trans (add_le_add h.size g.size)⟩

theorem Piece.neg (h : Piece i r A b) : Piece i r (-A) b :=
  ⟨fun _ hj a => (h.loc _ hj a).neg_left,by rw [norm_neg]; exact h.size⟩

theorem Piece.mul (h : Piece i r A b) (g : Piece i r B c) : Piece i r (A*B) (b*c) :=
  ⟨h.loc.mul g.loc,Coupled.bounded_mul h.size g.size⟩

theorem Piece.scale (h : Piece i r A b) (x : ℝ) : Piece i r ((x:ℂ) • A) (|x| * b) :=
  ⟨fun _ hj a => (h.loc _ hj a).smul_left _,by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.size (abs_nonneg _)⟩

theorem Piece.single (j : Site L) (a : Axis) (h : rad i.1 j.1 ≤ r) :
    Piece i r (σ j a) 1 := ⟨Local.single j a h,(norm_σ _ _).le⟩

theorem Piece.sum {α : Type} [Fintype α] {T : α → Obs L} {w : α → ℝ}
    (h : ∀ a, Piece i r (T a) (w a)) : Piece i r (∑ a, T a) (∑ a, w a) :=
  ⟨fun _ hj a => Commute.sum_left _ _ _ fun k _ => (h k).loc _ hj a,
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (h k).size)⟩

def Layer (A : Obs L) (r : ℕ) (b : ℝ) : Prop :=
  ∃ T : Cell L → Obs L, A = ∑ p, T p ∧ ∀ p, Piece (p,false) r (T p) b

theorem Layer.nonneg (h : Layer A r b) : 0 ≤ b := by
  obtain ⟨_,_,ht⟩ := h
  exact (ht 0).nonneg

theorem Layer.norm (h : Layer A r b) : ‖A‖ ≤ (L:ℝ)^2 * b := by
  obtain ⟨T,rfl,ht⟩ := h
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => (ht p).size)).trans_eq
  simp [Cell,nsmul_eq_mul,sq]

end Propagation
end Kitaev
