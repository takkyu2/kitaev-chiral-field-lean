module

public import Chiral.RibbonNorm
public import Chiral.FieldChern

/-!
# Ising strip algebra at the microscopic spin endpoint
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Schedule WeakSpin Continuation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {C : ℕ → ℝ}

/-- The exact compressed actions have strip-supported representatives up to a
rapidly decreasing correction in operator norm. -/
def Algebra (P : Obs L) (C : ℕ → ℝ) : Prop :=
  ∃ (c : Triad (Space L)) (F S : Bool → Obs L), Basis3 P c ∧
    Ising P F S ∧ DiagonalForm P c F S ∧
    ∀ a, F a = logical c (psi a) ∧ S a = logical c (sigma a) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ (∀ p : ℕ, δ * ((L:ℝ)+1)^p ≤ C p) ∧
        Implementation P a (F a) (S a) δ

theorem TwoStrips.algebra (h : TwoStrips P C) (hp : IsStarProjection P) :
    Algebra P (fun p => costFactor * C p) := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨c,_,_,hc,hc.ising,hc.diagonal_form,fun a => ⟨rfl,rfl,?_⟩⟩
  obtain ⟨X,Y,ε,hxy,he,hh⟩ := ht a
  refine ⟨costFactor*ε,mul_nonneg costFactor_pos.le he,fun p => ?_,
    hxy.implements hc hp he⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh _) costFactor_pos.le

def Loops (Q : Input) : Prop :=
  ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    (∃ F : Frame (Space L), Diagonalizes (Q.H L) F) ∧
    ∀ F, Diagonalizes (Q.H L) F → Algebra (band F) C

theorem loops_of {Q : Input} {K : Triple} (hm : NearModel x y m)
    (h : Realization Q x y m K) : Loops Q := by
  obtain ⟨hQ,_,_,_,d,hd,ht⟩ := h
  obtain ⟨b,hb,hs⟩ := uniform_strips hm hd
  refine ⟨fun p => costFactor * b p,fun p => mul_nonneg costFactor_pos.le (hb p),?_⟩
  filter_upwards [ht,hs,eventually_ge_atTop 2] with L hh hh' hL
  intro inst hl
  obtain ⟨_,h₀,h₁,_,⟨A,hA⟩,hw⟩ := hh hl
  rw [← h₁]
  refine ⟨(hw.1 1).2,fun F hF => ?_⟩
  obtain ⟨D,hD⟩ := (hw.1 0).2
  have he := scale_diag (hw.1 0).1 (spinH_hermitian hL _ _ _ _) h₀ hQ hD
  obtain ⟨hu,_,hv⟩ := hA.2.2.1 1
  apply TwoStrips.algebra _ (band_proj F)
  rw [hA.2.2.2.2 1 D F hD hF]
  exact hh' hl D he (A 1) hu hv

end Ribbon
end Kitaev
