module

public import Chiral.RibbonCarry

/-!
# Two thin spin strips on any transported vacuum triple
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Schedule Continuation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {U : Obs L} {C D : ℕ → ℝ} {F : Frame (Space L)}

def radius (L : ℕ) := 5*Nat.sqrt L+2

/-- Supported approximants at all polynomial orders, with a common basis. -/
def TwoStrips (P : Obs L) (D : ℕ → ℝ) : Prop :=
  ∃ c : Triad (Space L), Basis3 P c ∧
    ∀ a : Bool, ∃ X Y ε, StripPair a c (radius L) ε X Y ∧ 0 ≤ ε ∧
      ∀ k : ℕ, ε*((L:ℝ)+1)^k ≤ D k

theorem uniform_strips (hm : NearModel x y m) (hC : ∀ k, 0 ≤ C k) :
    ∃ D : ℕ → ℝ, (∀ k, 0 ≤ D k) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    ∀ F : Frame (Space L), Diagonalizes (exactH L x y m) F →
    ∀ U ∈ unitary (Obs L), LocalMap (star U) C → TwoStrips (dress U (band F)) D := by
  choose b hb hb' using budget_decays hm
  refine ⟨fun k => b (2*k) + 8*C (4+2*k),
    fun k => add_nonneg (hb _) (mul_nonneg (by norm_num) (hC _)),?_⟩
  filter_upwards [eventually_ge_atTop (sizeCut (exchange x y) m),
    eventually_ge_atTop 400] with L hL h₀
  intro inst hl F hf U hu hd
  have hn := square_scales h₀
  obtain ⟨c,hc,hh⟩ := reference_pair hm hl hL hf hn
  refine ⟨_,hc.dressed hu,fun a => ?_⟩
  obtain ⟨V,hV⟩ := hh a
  obtain ⟨A,B,δ,ha,hδ,ht⟩ := hV.carry hc hu hd hC (Nat.sqrt L)
  have he : 0 ≤ budget x y m (Nat.sqrt L) := Real.sqrt_nonneg _
  rw [show Nat.sqrt L*4+2+Nat.sqrt L = radius L by unfold radius; omega] at ha
  exact ⟨A,B,_,ha,add_nonneg he hδ,fun k => (hn.rapid he hδ hC ht k).trans
    (add_le_add (hb' _ _) le_rfl)⟩

end Ribbon
end Kitaev
