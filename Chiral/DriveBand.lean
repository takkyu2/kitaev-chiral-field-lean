module

public import Chiral.Drive

/-!
# Reduction of the spin band, width, local indistinguishability and clustering to the slow gap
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

namespace Drive
variable {d : Drive}

def rate (d : Drive) (g : ℝ) :=
  min (spinRate d.base d.mass/2) (exponent (pace d.bill+1) g/128)
def cost (d : Drive) (g : ℝ) :=
  2 * prefactor (spinRate d.base d.mass) + 8*routeFactor d.bill (pace d.bill) g
def scale (d : Drive) := strength d.K d.J d.field d.κ
def speed (d : Drive) := velocity d.K d.J d.field d.κ

def target (d : Drive) (L : ℕ) [NeZero L] := spinH d.K d.J d.field d.κ L

theorem reduce (hb : explicitRegime d.base d.mass) (hl : Even L)
    (hL : sizeCut d.base d.mass ≤ L) (hp : 0 < g) (hg : SlowGap (d.path : SitePath L) g)
    (hD : Diagonalizes (d.target L) D) :
    0 < d.rate g ∧ 0 ≤ d.cost g ∧ 0 < min (exponent d.speed g) (d.rate g) ∧
    g ≤ E (d.target L) 4 - E (d.target L) 3 ∧
    E (d.target L) 3 - E (d.target L) 1 ≤ 2*d.bill*L^2*(d.cost g * exp (-(d.rate g*L))) ∧
    (∀ i, Indist (band D) i (L/32) (d.cost g * exp (-(d.rate g*L)))) ∧
    (∀ R, InBand D R → ∀ i j x y, ‖connected R i j x y‖ ≤
        (factor d.scale g + 12*d.cost g) *
          exp (-(min (exponent d.speed g) (d.rate g) * separation i j))) := by
  have h₂ := size_ge hL
  have h₆ : 64 ≤ L := le_trans (by norm_num : 64 ≤ (2:ℕ)^246) (threshold_size hL)
  obtain ⟨F,hF⟩ := eigenbasis_exists (spinH_hermitian h₂ d.base 0 0 d.mass)
  have hs (i : Site L) : Indist (band F) i (L/8) (spinLocal d.base d.mass L) :=
    fun _ hx => physical_local hb hl hL hF hx
  have ht : Diagonalizes (put (d.path : SitePath L) 0) F := by rw [zero]; exact hF
  have hu : Diagonalizes (put (d.path : SitePath L) 1) D := by rw [one]; exact hD
  have he := slow_lower h₆ (d.regular h₂) hg hp ht hu hs
    (by have := (size_rate hb).1; unfold prefactor; positivity) (half_pos (size_rate hb).1)
  obtain ⟨hr,hn,hi,hw⟩ := he
  have hgap := constant_gap hg
  change 0 < d.rate g at hr
  change 0 ≤ d.cost g at hn
  rw [one] at hgap hw
  refine ⟨hr,hn,lt_min (exponent_pos _ hp) hr,hgap,hw,hi,?_⟩
  intro R hR i j x y
  apply spin_cluster h₂ d.K d.J d.field d.κ hD hp hgap hR hn hr
  simpa only [norm_σ,mul_one,Drive.cost,Drive.rate] using (hi i _ ((short_spin i x).move (by simp)))
end Drive

end Thermal
end Kitaev
