module

public import Chiral.Gate

/-!
# Local transport along a finite-volume path with a uniform spectral gap
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ} {C : Obs L → Prop}

def low3 (H : Op d) : Op d := by
  classical
  exact if h : H.IsHermitian then band (Classical.choose (eigenbasis_exists h)) else 0

theorem low3_spec (hh : H.IsHermitian) : ∃ B, Diagonalizes H B ∧ low3 H = band B := by
  classical
  rw [low3,dite_eq_left hh]
  exact ⟨_,Classical.choose_spec (eigenbasis_exists hh),rfl⟩

theorem low3_eq (hh : H.IsHermitian) (hf : Diagonalizes H F) (hs : E H 3 < E H 4) :
    low3 H = band F := by
  obtain ⟨D,hD,he⟩ := low3_spec hh
  have hl : dress (1:Op d) H = H := by simp [dress]
  have ht := band_covariant (U := 1) (OneMemClass.one_mem _) hh hf
    (D := D) (by rw [hl]; exact hD) hs
  simpa only [he,dress,one_mul,star_one,mul_one] using ht

structure Route (Y : ℝ → Obs L) (C : Obs L → Prop) (n : ℕ) (a v g : ℝ) : Prop where
  herm : ∀ t ∈ Set.Icc (0:ℝ) 1, (Y t).IsHermitian
  speed : ∀ t ∈ Set.Icc (0:ℝ) 1, Speed (Y t) 1 v
  terms : ∀ t ∈ Set.Icc (0:ℝ) 1, Layer (Y t) 1 a
  gap : ∀ t ∈ Set.Icc (0:ℝ) 1, g ≤ E (Y t) 4 - E (Y t) 3
  move : ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ 1 → Change C n (Y u-Y t) (a*(u-t))

def tripCost (a v g : ℝ) (n L : ℕ) :=
  24/g*small a v g n L + exp (-(exponent (v+1) g*n))

theorem Route.local_unitary (hL : 2 ≤ L) (hn : 0 < n) (hg : 0 < g)
    {Y : ℝ → Obs L} (h : Route Y C n a v g) :
    Joins C (low3 (Y 0)) (low3 (Y 1)) (tripCost a v g n L) := by
  let b := big a v n L
  let u := linearBill b
  refine Joins.path (P := fun t => low3 (Y t)) (a := g/(24*(|u|+1)))
    (s := 24/g*small a v g n L) (b := 24/g*quadraticBill b)
    (by positivity) ?_ (exp_pos _)
  intro x y hx hxy hy hδ
  have h₁ : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have h₂ : y ∈ Set.Icc (0:ℝ) 1 := ⟨hx.trans hxy,hy⟩
  obtain ⟨D,hD,hx'⟩ := low3_spec (h.herm x h₁)
  obtain ⟨F,hF,hy'⟩ := low3_spec (h.herm y h₂)
  rw [hx',hy']
  have he : 24*(u*(y-x)) ≤ g := by
    have hr := (le_div_iff₀ (by positivity : 0 < 24*(|u|+1))).mp hδ
    linarith only [hr,mul_le_mul_of_nonneg_right (le_abs_self u) (sub_nonneg.mpr hxy),hxy]
  have hw := h.terms x h₁
  exact one_step hL hn hw.nonneg hg (h.herm x h₁) hD (h.speed x h₁) hw (h.gap x h₁)
    (h.herm y h₂) hF (by linarith [h.gap y h₂])
    (h.move x y hx hxy hy) (sub_nonneg.mpr hxy) he

end Thermal
end Kitaev
