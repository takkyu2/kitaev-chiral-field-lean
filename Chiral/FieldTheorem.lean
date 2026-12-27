module

public import Chiral.PeriodicSpace
public import Chiral.PureChern
public import Chiral.WholeCAR
public import Chiral.RibbonTheorem

/-!
# The weak-field theorem including the common periodic state and all even moments
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B h : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}

open Effective
variable {Q : Input} {C σ β η : ℝ} {v₀ : Triple}

def Bulk (Q : Input) (σ : ℝ) : Prop :=
  GNS.Periodic Q ∧ ∃ (x y m : ℝ) (B : Triple), 0 < m*σ ∧
    Effective.line x y m σ ∧ Realization Q x y m B ∧ WickLimit Q x y m B ∧
    BulkCAR.FullWick Q x y m B ∧ BulkCAR.SpinCAR Q x y m B ∧ Claim.Fusion Q

theorem Chosen.bulk (h : Chosen Q q c r τ) (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) : Bulk Q Q.z :=
  ⟨GNS.periodic_of (SpinLimit.common h hd) (h.spin_phase hc hC hd).1,
    _,_,_,_,h.direction,line_of_mass h.ref.hx h.ref.hy h.direction,h.realizes hd,h.wick_limit,
    h.full_wick,BulkCAR.spinCAR (h.realizes hd) (h.spin_phase hc hC hd).1 h.full_wick,
    (Ribbon.loops_of h.ref (h.realizes hd)).fusion⟩

theorem field_theorem (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
    ∀ Q : Input, 0 < Q.energy → Around Q.axes → Q.q ≤ q → c*q^r ≤ |Q.z| →
      SpinPhase Q (A * |Q.z| ^ τ) ∧ Bulk Q Q.z := by
  obtain ⟨C,hC,hh⟩ := field_scale hc hr ht he
  obtain ⟨δ,hδ,hs⟩ := small_interval hh
  refine ⟨_,δ,add_pos (mul_pos (by norm_num : (0:ℝ)<2) hC) (price_pos hc r),hδ,?_⟩
  intro q hq hq' Q hK hX hb hz
  obtain ⟨h,hd⟩ := hs q hq hq' Q hK hX hb hz
  exact ⟨(h.spin_phase hc hC hd).1,h.bulk hc hC hd⟩

theorem Pure.bulk (h : Pure Q β C) (hβ : 0 < β) (hb : Bulk Q Q.z) :
    Bulk Q (Coupled.product Q.h) := by
  obtain ⟨hp,x,y,m,B,hm,_,hr,hw⟩ := hb
  have hs : 0 < m * Coupled.product Q.h := by
    rcases mul_pos_iff.mp hm with ha|ha
    · exact mul_pos ha.1 (h.sign_match.mp ha.2)
    have hn : Coupled.product Q.h ≤ 0 := not_lt.mp (fun hh => ha.2.not_gt (h.sign_match.mpr hh))
    exact mul_pos_of_neg_of_neg ha.1 (lt_of_le_of_ne hn (h.nonzero hβ))
  exact ⟨hp,x,y,m,B,hs,line_of_mass hr.2.1 hr.2.2.1 hs,hr,hw⟩

def MagneticPhase (Q : Input) (e : ℝ) : Prop :=
  SpinPhase Q e ∧ Q.M = 4*nodeFactor Q.axes*cubic Q.axes * |Coupled.product Q.h| / Q.energy^2 ∧
  Coupled.product Q.h ≠ 0 ∧ Bulk Q (Coupled.product Q.h)

theorem magnetic_theorem (hC : 0 ≤ C) (hβ : 0 < β) (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input, Pure Q β C → Q.amp < δ →
      MagneticPhase Q (A*Q.amp^(1-η)) := by
  obtain ⟨A,δ,ha,hd,hs⟩ := pure_reduction (P := fun Q => Bulk Q Q.z)
    hC hβ hη hη' (fun _ ht he => field_theorem (pureFloor_pos hβ hC) (le_refl 3) ht he)
  refine ⟨A,δ,ha,hd,?_⟩
  intro Q h hq
  obtain ⟨h₁,h₂⟩ := hs Q h hq
  exact ⟨h₁,h.mass_eq,h.nonzero hβ,h.bulk hβ h₂⟩

theorem direction_theorem (hC : 0 ≤ C) (hv : Coupled.product v₀ ≠ 0)
    (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Around Q.axes → Q.κ = 0 → ∀ t : ℝ, t ≠ 0 → Q.h = t • v₀ →
    |Q.J| ≤ C * Q.energy * Q.amp → Q.amp < δ → MagneticPhase Q (A*Q.amp^(1-η)) := by
  obtain ⟨A,δ,ha,hd,hs⟩ := magnetic_theorem hC (inclination_pos hv) hη hη'
  exact ⟨A,δ,ha,hd,fun Q hk hx hκ _ ht hh hj =>
    hs Q (Pure.of_direction hk hx hκ hv ht hh hj)⟩

end WeakSpin
end Kitaev
