module

public import Chiral.Twirl
public import Chiral.Outside

/-!
# Torus volume bounds and approximation on a cell ball
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

def segment (x : ZMod L) (r : ℕ) := Finset.univ.filter (fun y => ringDist x y ≤ r)

theorem segment_card (x : ZMod L) (r : ℕ) : (segment x r).card ≤ 2*(r+1) := by
  let f (a : Bool × Fin (r+1)) := if a.1 then x - (a.2.val : ZMod L) else x + (a.2.val : ZMod L)
  have he : (Finset.univ : Finset (Bool × Fin (r+1))).card = 2*(r+1) := by simp
  rw [← he]
  apply Finset.card_le_card_of_surjOn f
  intro y hy
  have hh : min (x-y).val (y-x).val ≤ r := (Finset.mem_filter.mp hy).2
  rcases min_le_iff.mp hh with hh | hh
  · exact ⟨(true,⟨_,Nat.lt_succ_of_le hh⟩),Finset.mem_univ _,by simp [f]⟩
  exact ⟨(false,⟨_,Nat.lt_succ_of_le hh⟩),Finset.mem_univ _,by simp [f]⟩

def cells (p : Cell L) (r : ℕ) := segment p.1 r ×ˢ segment p.2 r

@[simp] theorem cells_mem : q ∈ cells p r ↔ rad p q ≤ r := by
  simp [cells,segment,rad]

theorem cells_card (p : Cell L) (r : ℕ) : (cells p r).card ≤ 4*(r+1)^2 := by
  rw [cells,Finset.card_product]
  exact (Nat.mul_le_mul (segment_card _ _) (segment_card _ _)).trans_eq (by ring)

def region (p : Cell L) (r : ℕ) : Finset (Index (Site L)) :=
  (cells p r ×ˢ Finset.univ) ×ˢ Finset.univ

@[simp] theorem region_mem {j : Index (Site L)} : j ∈ region p r ↔ rad p j.1.1 ≤ r := by
  simp [region]

theorem region_card (p : Cell L) (r : ℕ) : (region p r).card ≤ 16*(r+1)^2 := by
  simp only [region,Finset.card_product,Finset.card_univ,Fintype.card_bool]
  have hh := cells_card p r
  omega

theorem outside (ha : Local i r A) (j : Index (Site L)) (hj : j ∉ region i.1 r) :
    Commute A (gen j) := ha _ (lt_of_not_ge (mt region_mem.mpr hj)) _

theorem localized (ha : Local i r A) (B : Obs L) :
    ‖bracket A B‖ ≤ ‖A‖ * ∑ j ∈ region i.1 r, ‖bracket (gen j) B‖ :=
  region_bound (region i.1 r) (fun j hj => region_mem.mpr ((region_mem (j := j)).mp hj)) (outside ha) B

theorem all_axes (h : ∀ b : Bool, Commute A (gen (i,b))) (a : Axis) : Commute A (σ i a) := by
  have hx : Commute A (σ i 0) := h false
  have hz : Commute A (σ i 2) := h true
  have hy := hz.mul_right hx
  rw [show σ i 2 * σ i 0 = Complex.I • σ i 1 from σ_cyclic i 2] at hy
  have hu := hy.smul_right Complex.I⁻¹
  rw [inv_smul_smul₀ Complex.I_ne_zero] at hu
  fin_cases a
  · exact hx
  · exact hu
  · exact hz

theorem truncate (i : Site L) (r : ℕ) (A : Obs L) :
    ∃ B, Local i r B ∧ ‖B‖ ≤ ‖A‖ ∧
      ‖A-B‖ ≤ (∑ j ∈ (region i.1 r)ᶜ, ‖bracket (gen j) A‖)/2 ∧
      (A.IsHermitian → B.IsHermitian) := by
  obtain ⟨B,hb,hn,he,_,hh⟩ := partial_average (region i.1 r)ᶜ A
  exact ⟨B,fun j hj => all_axes (fun b => hb (j,b) (by
    rw [Finset.mem_compl,region_mem]; exact Nat.not_le_of_lt hj)),hn,he,hh⟩

end Propagation
end Kitaev
