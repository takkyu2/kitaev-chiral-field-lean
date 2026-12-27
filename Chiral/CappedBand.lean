module

public import Chiral.CappedPath
public import Chiral.Cluster

/-!
# Width and clustering at every intermediate spatial profile
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real Paths Propagation
open scoped MatrixOrder

variable {a b c d s t u v g : ℝ} {L : ℕ} [NeZero L]
variable {i j : Site L} {R V : Obs L} {D F : Frame (Space L)}
variable {T : SitePath L} {f w : Cell L → ℝ}
variable {p : Cell L}

/-- The same rate, width and prefactor for every stopping profile. -/
theorem slow_band (hL : 64 ≤ L) (h : Regular T a) (hg : SlowGap T g) (hp : 0 < g)
    (hf : Slow f) (hD : Diagonalizes (put T 0) D) (hF : Diagonalizes (put T f) F)
    (hi : ∀ i, Indist (band D) i (L/8) (s*exp (-(t*L)))) (hs : 0 ≤ s) (ht : 0 < t) :
    let c := min t (exponent (pace a+1) g/128)
    let C := 2*s + 8*routeFactor a (pace a) g
    0 < c ∧ 0 ≤ C ∧ (∀ i, Indist (band F) i (L/32) (C*exp (-(c*L)))) ∧
      E (put T f) 3 - E (put T f) 1 ≤ 2*a*L^2*(C*exp (-(c*L))) := by
  have hw := slow_lower hL (h.capped hf) (hg.capped hf) hp
    (D := D) (F := F) (by rwa [cap_zero T hf]) (by rwa [cap_one T hf]) hi hs ht
  rwa [cap_one T hf] at hw

theorem slow_cluster (hL : 2 ≤ L) (h : Regular T a) (hg : SlowGap T g) (hp : 0 < g)
    (hf : Slow f) (hF : Diagonalizes (put T f) F) (hR : InBand F R) (hs : 0 ≤ s) (ht : 0 < t)
    (hi : Indist (band F) i (L/32) (s*exp (-(t*L)))) (j : Site L) (x y : Axis) :
    ‖connected R i j x y‖ ≤
      (factor a g + 12*s) * exp (-(min (exponent (pace a) g) t * separation i j)) := by
  have hl := h.layer hf
  have hv : Speed (put T f) 1 (pace a) := by
    simpa only [pace,Nat.cast_one,mul_one,one_mul] using hl.speed (μ := 1) zero_le_one
  apply (cluster_raw (s := s*exp (-(t*L))) hL (h.hermitian hf) hF hp (hg _ hf) hv hl hR i j x y _).trans
  · exact scale_decay (b := L) hp hs h.nonneg ht.le (by positivity) (by exact_mod_cast separation_le i j)
  simpa only [norm_σ,mul_one] using (hi _ ((short_spin i x).move (by simp)))

end Thermal
end Kitaev
