module

public import Chiral.TriadRadius
public import Chiral.TriadRead

/-!
# Read the mass sign from the same local probe throughout the microscopic deformation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter WeakSpin Continuation Triad
open scoped MatrixOrder

variable {Q : Input} {M e σ : ℝ}

/-- The probe is a prescribed Pauli projection of the transported three-spin
operator. One radius works at every time and in every state of the band. -/
theorem Phase.readout (h : Phase Q M e σ) :
    ∃ (x y m : ℝ) (B : Triple) (d : ℕ → ℝ) (k : ℕ),
      0 < m*σ ∧ Effective.line x y m σ ∧ Road Q M x y m B ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
        let H := homotopy Q x y m B L
        H 1 = Q.H L ∧ (∃ A, Follows H A d) ∧
        ∀ A, Follows H A d → ∀ j r, k ≤ r →
          let V := probe (A j) r
          Local (0,false) (1+r) V ∧ V.IsHermitian ∧ ‖V‖ ≤ 3 ∧
          ∀ F R, Diagonalizes (H j) F → InBand F R →
            3*(m*σ)/(4+6*|m|) ≤ σ*(mean R (dress (A j) (operator L))).re ∧
            3*(m*σ)/(4+6*|m|)/2 ≤ σ*(mean R V).re ∧ 0 < σ*(mean R V).re := by
  obtain ⟨_,_,x,y,m,B,hm,hl,hr,_⟩ := h
  obtain ⟨d,hd,hh⟩ := hr.2.2.2.2
  have hb : 0 < 3*(m*σ)/(4+6*|m|) := by positivity
  obtain ⟨k,hk⟩ := Triad.radius hb σ d
  refine ⟨x,y,m,B,d,k,hm,hl,hr,?_⟩
  filter_upwards [hh,eventually_ge_atTop 3] with L hL h3
  intro inst hEven
  obtain ⟨_,_,hend,_,ha,hs⟩ := hL hEven
  refine ⟨hend,ha,?_⟩
  intro A hA j r hkr
  have hu := (hA.2.2.1 j).1
  obtain ⟨h₁,h₂,h₃⟩ := probe_spec (by omega) hu r
  refine ⟨h₁,h₂,h₃,?_⟩
  intro F R hF hR
  have ht := (hs.2 A d hA j).2 F hF
  have hp := signed_bound h3 hr.2.1 hr.2.2.1 hm hu ht hR
  have hc := retains hd (hA.2.2.1 j).2.1 hR.1 hp (hk r hkr)
  exact ⟨hp,hc,(half_pos hb).trans_le hc⟩

end Claim
end Kitaev
