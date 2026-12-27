module

public import Chiral.DriveBand
public import Chiral.CappedBand

/-!
# Band estimates at all prescribed spatial times
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real Paths Propagation
open scoped MatrixOrder

variable {a b c s t u v g : ℝ} {L : ℕ} [NeZero L]
variable {i j : Site L} {R V : Obs L} {D F : Frame (Space L)}
variable {T : SitePath L} {f w : Cell L → ℝ}
variable {p : Cell L}

namespace Drive
variable {d : Drive}

def allRate (d : Drive) (g : ℝ) := min (exponent (pace d.bill) g) (d.rate g)
def allFront (d : Drive) (g : ℝ) := factor d.bill g + 12*d.cost g

/-- Simultaneous control over the entire set of slow profiles, including
the zero and unit profiles. The positive rates are independent of the profile. -/
theorem stopped (hb : explicitRegime d.base d.mass) (hl : Even L)
    (hL : sizeCut d.base d.mass ≤ L) (hp : 0 < g) (hg : SlowGap (d.path : SitePath L) g)
    (hf : Slow f) (hD : Diagonalizes (put d.path f) D) :
    0 ≤ d.cost g ∧ 0 < d.allRate g ∧
    E (put d.path f) 3 - E (put d.path f) 1 ≤ 2*d.bill*L^2*(d.cost g * exp (-(d.rate g*L))) ∧
    (∀ i, Indist (band D) i (L/32) (d.cost g * exp (-(d.rate g*L)))) ∧
    (∀ R, InBand D R → ∀ i j x y, ‖connected R i j x y‖ ≤
        d.allFront g * exp (-(d.allRate g * separation i j))) := by
  have h₂ := size_ge hL
  have h₆ : 64 ≤ L := le_trans (by norm_num : 64 ≤ (2:ℕ)^246) (threshold_size hL)
  obtain ⟨F,hF⟩ := eigenbasis_exists (spinH_hermitian h₂ d.base 0 0 d.mass)
  have hs (i) : Indist (band F) i (L/8) (spinLocal d.base d.mass L) :=
    fun _ hx => physical_local hb hl hL hF hx
  have ht : Diagonalizes (put (d.path : SitePath L) 0) F := by rw [zero]; exact hF
  obtain ⟨hr,hn,hi,hw⟩ := slow_band h₆ (d.regular h₂) hg hp hf ht hD hs
    (by have := (size_rate hb).1; unfold prefactor; positivity) (half_pos (size_rate hb).1)
  exact ⟨hn,lt_min (exponent_pos _ hp) hr,hw,hi, fun _ hR i j x y =>
    slow_cluster h₂ (d.regular h₂) hg hp hf hD hR hn hr (hi i) j x y⟩

end Drive

end Thermal
end Kitaev
