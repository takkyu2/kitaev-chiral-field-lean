module

public import Chiral.SpatialPhase

/-!
# The spatial theorem with both physical choices of leading mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ β C c r τ η A D e b d u t z : ℝ}

/-- The leading mass can include two competing contributions. Only the
magnitude of their sum requires a lower bound. -/
theorem spatial_mixed (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
      ∀ Q : Input, 0 < Q.energy → Window radius Q.axes → Q.q ≤ q → c*q^r ≤ |signedMass cubic Q| →
        Spatial Q (mixedMass cubic Q) (A * |signedMass cubic Q| ^ τ) (signedMass cubic Q) := by
  obtain ⟨A,δ,hA,hδ,h⟩ := all_profiles hc hr ht he
  refine ⟨A,δ,hA,hδ,?_⟩
  intro q hq hq' Q hk hw hb hz
  have hu : signedMass cubic Q = Q.z := Q.bare_formula.symm
  rw [hu] at hz
  rw [mixedMass,hu]
  exact h q hq hq' Q hk hw hb hz

theorem Spatial.increase {M e f σ : ℝ} (h : Spatial Q M e σ) (he : e ≤ f) :
    Spatial Q M f σ := by
  obtain ⟨hp,x,y,m,B,hm,hl,hr,hb,a,F,d,ha,hF,hd,hs⟩ := h
  refine ⟨hp,x,y,m,B,hm,hl,hr,hb,a,F,d,ha,hF,hd,?_⟩
  filter_upwards [hs] with L hL
  intro inst h₀ s hw
  obtain ⟨h₁,h₂,h₃,h₄,h₅,ht⟩ := hL h₀ s hw
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun t => ⟨(ht t).1,(ht t).2.increase he⟩⟩

theorem Spatial.magnetic (hp : Spatial Q Q.M e Q.z) (h : WeakSpin.Pure Q β C) (hβ : 0 < β) :
    Spatial Q (magneticMass cubic Q) e (Coupled.product Q.h) := by
  rw [magneticMass,← h.mass_eq]
  obtain ⟨hM,x,y,m,B,hm,_,hr,hb⟩ := hp
  have hs : 0 < m * Coupled.product Q.h := by
    rcases mul_pos_iff.mp hm with ha|ha
    · exact mul_pos ha.1 (h.sign_match.mp ha.2)
    have hn : Coupled.product Q.h ≤ 0 := not_lt.mp (fun hh => ha.2.not_gt (h.sign_match.mpr hh))
    exact mul_pos_of_neg_of_neg ha.1 (lt_of_le_of_ne hn (h.nonzero hβ))
  exact ⟨hM,x,y,m,B,hs,Effective.line_of_mass hr.2.1 hr.2.2.1 hs,hr,hb⟩

theorem spatial_magnetic (hC : 0 ≤ C) (hβ : 0 < β) (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
      0 < Q.energy → Window radius Q.axes → Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
      β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp →
        Spatial Q (magneticMass cubic Q) (A*Q.amp^(1-η)) (Coupled.product Q.h) := by
  let τ := (1-η)/3
  have ht : 0 < τ := by unfold τ; linarith
  obtain ⟨A,δ,hA,hδ,hs⟩ := all_profiles (pureFloor_pos hβ hC) (le_refl 3) ht
    (by unfold τ; linarith)
  have hc := pureScale_pos hC
  refine ⟨A*powerFactor C τ,min δ (1/100)/pureScale C,mul_pos hA (powerFactor_pos hC τ),
    div_pos (lt_min hδ (by norm_num)) hc,?_⟩
  intro Q hk hx hκ ha hq hb hj
  have h : WeakSpin.Pure Q β C := ⟨hk,hx,hκ,ha,hb,hj⟩
  rw [lt_div_iff₀ hc,mul_comm,lt_min_iff] at hq
  have hp := hs _ (mul_pos hc h.amp) hq.1 Q hk hx (h.bound hC) (h.z_floor hC)
  refine (hp.magnetic h hβ).increase ?_
  rw [mul_assoc,← show 3*τ = 1-η by unfold τ; ring]
  exact mul_le_mul_of_nonneg_left (h.power hC ht hq.2.le) hA.le

end Claim
end Kitaev
