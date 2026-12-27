module

public import Chiral.RouteTransfer

/-!
# Exponential local estimates from spatially split gapped paths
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

def outsideTest (i : Site L) (n : ℕ) (X : Obs L) :=
  ∃ (k : Site L) (x : Axis), 4*n < separation i k ∧ X = σ k x

theorem safe_near (h : separation i j ≤ 3*n) : Safe (outsideTest i n) j n := by
  intro A ha B hb
  have hv : Local i (4*n) A := ha.move (by change separation i j + n ≤ 4*n; omega)
  obtain ⟨k,x,hk,rfl⟩ := hb
  exact hv k hk x

theorem safe_far (h : 2*n < separation i j) : Safe (Local i n) j n := by
  intro A ha B hb
  exact (hb.far ha (by rw [← two_mul]; exact h)).symm

theorem widened {U : Obs L} (hc : ∀ B, outsideTest i n B → Commute U B)
    (hx : Local i n W) : Local i (4*n) (dress (star U) W) := by
  rw [dress,star_star]
  intro k hk x
  have hu := hc (σ k x) ⟨k,x,hk,rfl⟩
  have hv : Commute (star U) (σ k x) := by
    have he := congrArg star hu.eq
    rw [star_mul,star_mul,show star (σ k x) = σ k x from σ_hermitian _ _] at he
    exact he.symm
  exact (hv.mul_left (hx k (by omega) x)).mul_left hu

theorem near_far {Z : Obs L} (hz : IsStarProjection Z)
    (hi : Indist (band D) i (4*n) s)
    (hu : Joins (outsideTest i n) (band D) V a) (hv : Joins (Local i n) V Z b) :
    Indist Z i n (2*s+4*(a+b)) := by
  obtain ⟨U,hu,hc,he⟩ := hu
  obtain ⟨T,ht,hd,hf⟩ := hv
  intro X hx
  obtain ⟨z,hl⟩ := hi _ (widened hc hx)
  exact transfer hu ht hz (step_together ht he hf) (hd X hx) z hl

def routeError (a v g : ℝ) (n L : ℕ) (s : ℝ) := 2*s + 8*tripCost a v g n L

theorem local_route (hL : 2 ≤ L) (hn : 0 < n) (hg : 0 < g)
    {Y Z : ℝ → Obs L} {F : Frame (Space L)}
    (hY : Route Y (outsideTest i n) n a v g) (hZ : Route Z (Local i n) n a v g)
    (he : Y 1 = Z 0) (hD : Diagonalizes (Y 0) D) (hF : Diagonalizes (Z 1) F)
    (hi : Indist (band D) i (4*n) s) :
    Indist (band F) i n (routeError a v g n L s) := by
  have hx := hY.local_unitary hL hn hg
  have hy := hZ.local_unitary hL hn hg
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rw [low3_eq (hY.herm _ h₀) hD (by linarith only [hg,hY.gap _ h₀]),he] at hx
  rw [low3_eq (hZ.herm _ h₁) hF (by linarith only [hg,hZ.gap _ h₁])] at hy
  exact (near_far (band_proj _) hi hx hy).mono le_rfl (by unfold routeError; exact le_of_eq (by ring))

end Thermal
end Kitaev
