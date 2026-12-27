module

public import Chiral.RibbonCore
public import Chiral.RibbonDress

/-!
# Simultaneous phase choices for both noncontractible directions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Schedule
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {c : Triad (Space L)} {F : Frame (Space L)}

/-- The fermion sign and the normalized noninvertible operator on the same triple. -/
structure Action (a : Bool) (c : Triad (Space L)) (X Y : Obs L) (ε : ℝ) : Prop where
  sign₀ : ‖act X (c 0) - c 0‖ ≤ ε
  sign₁ : ‖act X (c (partner a)) - c (partner a)‖ ≤ ε
  sign₂ : ‖act X (c (partner (!a))) + c (partner (!a))‖ ≤ ε
  send₀ : ‖act Y (c 0) - c (partner a)‖ ≤ ε
  send₁ : ‖act Y (c (partner a)) - c 0‖ ≤ ε
  send₂ : ‖act Y (c (partner (!a)))‖ ≤ ε

structure StripPair (a : Bool) (c : Triad (Space L)) (r : ℕ) (ε : ℝ) (X Y : Obs L) : Prop
    extends Action a c X Y ε where
  stripX : Supported a 0 r X
  stripY : Supported a 0 r Y
  hermX : X.IsHermitian
  hermY : Y.IsHermitian
  normX : ‖X‖ ≤ 1
  normY : ‖Y‖ ≤ 1

def phases (z : Bool → ℂ) : Fin 3 → ℂ := ![1,z true,z false]

@[simp] theorem phases_zero (z : Bool → ℂ) : phases z 0 = 1 := rfl

@[simp] theorem phases_partner (z : Bool → ℂ) (a : Bool) : phases z (partner a) = z a := by
  cases a <;> rfl

theorem phases_norm {z : Bool → ℂ} (hz : ∀ a, ‖z a‖ = 1) (i : Fin 3) : ‖phases z i‖ = 1 := by
  fin_cases i
  · exact norm_one
  · exact hz true
  · exact hz false

theorem Resolved.joint (h : Resolved P x y m c) {z : Bool → ℂ} (he : Exchange a c (z a) X ε)
    (hn : 0 ≤ ε) : Action a (fun i => phases z i • c i) (parityLoop a 0) X ε := by
  obtain ⟨h₀,h₁,h₂⟩ := h.parity a
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [h₀] using hn
  · simpa [h₁] using hn
  · simpa [h₂] using hn
  · simpa using he.1
  · simpa using he.2.1
  · simpa [he.2.2] using hn

set_option maxHeartbeats 400000 in
theorem reference_pair (hm : NearModel x y m) (hl : Even L)
    (hL : sizeCut (exchange x y) m ≤ L) (hf : Diagonalizes (exactH L x y m) F)
    (hn : Scales L n) :
    ∃ c : Triad (Space L), Basis3 (band F) c ∧
    ∀ a, ∃ V, StripPair a c (n*4+2) (budget x y m n) (parityLoop a 0) V := by
  obtain ⟨e,V,he,hv,ho,hs⟩ := Effective.three_vacua hm hl hL hf
  obtain ⟨u,hu⟩ := resolve hl (size_ge hL) he hv ho hs
  choose z Y hz hY hh hy hswap using hu.exchange hm hl hL hf hn
  have hc := hu.toBasis3.rephase (phases_norm hz)
  have hb : 0 ≤ budget x y m n := Real.sqrt_nonneg _
  exact ⟨_,hc,fun a => ⟨Y a,hu.joint (z := z) (a := a) (hswap a) hb,
    (parity_supported a 0).enlarge (Nat.zero_le _),hY a,(parity_reflect a 0).herm,hh a,
    (CStarRing.norm_of_mem_unitary (parity_reflect a 0).unit).le,hy a⟩⟩

end Ribbon
end Kitaev
