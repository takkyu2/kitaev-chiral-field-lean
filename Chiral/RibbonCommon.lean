module

public import Chiral.RibbonOrder

/-!
# Equal longitudinal signs and opposite transverse signs
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {c : Triad (Space L)}

theorem Resolved.parity (h : Resolved P x y m c) (a : Bool) :
    act (parityLoop a 0) (c 0) = c 0 ∧
    act (parityLoop a 0) (c (partner a)) = c (partner a) ∧
    act (parityLoop a 0) (c (partner (!a))) = -c (partner (!a)) := by
  obtain ⟨g,hg,h₀⟩ := h.sectors 0
  obtain ⟨k,hk,h₁⟩ := h.sectors (partner a)
  obtain ⟨j,hj,h₂⟩ := h.sectors (partner (!a))
  exact ⟨parity_pair hg (h.normal _) (by simp [h₀,hol,(partner_ne (!a)).symm]),
    parity_pair hk (h.normal _) (by simp [h₁,hol]),
    parity_single hj (h.normal _) (by simp [h₂,hol])⟩

theorem Resolved.common (h : Resolved P x y m c) (a : Bool)
    (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : m ≠ 0) (hb : |m| ≤ 1)
    (hn : n*4+2 < L/2) (hp : X ∈ exterior (strip a p (n*4+2))) :
    ‖mean (pure (c (partner a))) X - mean (pure (c 0)) X‖ ≤
      4 * (Fintype.card (Pin L):ℝ)^2 * SignApprox.err (bulkGap x y m / 32) n * ‖X‖ := by
  obtain ⟨g,hg,h₀⟩ := h.sectors 0
  obtain ⟨k,hk',h₁⟩ := h.sectors (partner a)
  apply strip_means hk' hg (pure_nonzero (h.normal _)) (pure_nonzero (h.normal _))
    hL hl hx hy hk hb hn _ hp
  simp [h₀,h₁,hol,(partner_ne (!a)).symm]

theorem on_pure_left (α : Ket (Space L)) (X : Obs L) :
    X * pure α = vecMulVec (act X α).ofLp (star α.ofLp) := by
  rw [pure,mul_vecMulVec]; rfl

theorem Basis3.low {F : Frame (Space L)} (h : Basis3 (band F) c) (i : Fin 3) :
    InBand F (pure (c i)) := by
  apply in_band (h.normal i)
  rw [on_pure_left,h.fixes_ray]; rfl

end Ribbon
end Kitaev
