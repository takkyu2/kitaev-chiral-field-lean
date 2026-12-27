module

public import Chiral.EvenShape

/-!
# Time reversal and Hermiticity of the exchange corrections
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

theorem Signed.mul {z₁ z₂ : ℂ} (ha : Signed z₁ A) (hb : Signed z₂ B) :
    Signed (z₁*z₂) (fun t => A t * B t) := by
  have hh := Echo.mul ha hb
  have he : (z₁ • A) * (z₂ • B) = (z₁*z₂) • (A*B) := by
    funext t
    simp only [Pi.mul_apply,Pi.smul_apply,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm z₂ z₁]
  rw [he] at hh
  exact hh

def parityOf : Kind → ℂ
  | none => 1
  | some _ => -1

theorem signed_unit (r : Tile) (α : Kind) :
    Signed (parityOf α) (fun t => unitSeed (t.site (r,false)) α) := by
  cases α with
  | some a => exact signed_ends _ _
  | none =>
    change Signed 1 (fun t => otherArms (t.site (r,false)))
    unfold otherArms
    refine Signed.sum _ (F := fun a t => ∑ b, if a = b then 0 else
      Kitaev.pair (t.site (r,false),nbr (t.site (r,false)) a) b) fun a => ?_
    refine Signed.sum _ (F := fun b t => if a = b then 0 else
      Kitaev.pair (t.site (r,false),nbr (t.site (r,false)) a) b) fun b => ?_
    by_cases he : a = b
    · simp only [ite_eq_left he]
      exact Signed.zero _
    simp only [ite_eq_right he]
    simpa only [neg_mul,one_mul,neg_neg,View.neighbor,Kitaev.pair] using
      (signed_spin (r,false) b).mul (signed_spin (r+shift a,true) b)

theorem signed_sprout (α : Kind) : Signed (parityOf α) (sprout α) := by
  have he := signed_unit 0 α
  simp only [View.origin] at he
  exact he

theorem signed_spread (α : Kind) : Signed (parityOf α) (spread α) :=
  Signed.sum _ (F := fun r t => unitSeed (t.site (r,false)) α) fun r => signed_unit r α

theorem echo_two (hx : Near x) (hy : Near y) (J : ℝ) (h : Triple) :
    Echo (evenTwo x y J h) (evenTwo x y J h) := by
  suffices he : Signed 1 (evenTwo x y J h) by simpa only [Signed,one_smul] using he
  refine Signed.sum _ (F := fun α t => (coeff J h α)^2 • pairJet x y α t) fun α => ?_
  have he := (signed_sprout α).two (signed_spread α) hx hy cutEnergy_pos
  rw [show parityOf α * parityOf α = 1 by cases α <;> simp [parityOf]] at he
  exact he.real _

theorem echo_three (hx : Near x) (hy : Near y) (J : ℝ) (h : Triple) :
    Echo (evenThree x y J h) (evenThree x y J h) := by
  suffices he : Signed 1 (evenThree x y J h) by simpa only [Signed,one_smul] using he
  have ht (α β γ : Kind) : Signed (parityOf α * parityOf β * parityOf γ) (tripleJet x y α β γ) :=
    (signed_sprout α).three (signed_spread β) (signed_spread γ) hx hy cutEnergy_pos
  refine Signed.sum _ (F := fun a t => (J*(h a)^2) • mixedJet x y a t) fun a => ?_
  have h₁ := ht none a a
  have h₂ := ht a none a
  have h₃ := ht a a none
  simp only [parityOf,neg_mul,one_mul,neg_neg] at h₁ h₂ h₃
  exact ((h₁.add h₂).add h₃).real _

theorem other_herm (i : Site L) : (otherArms i).IsHermitian := by
  refine herm_sum fun a => herm_sum fun b => ?_
  split
  · exact isHermitian_zero
  exact pair_hermitian (e := (i,nbr i a)) (nbr_ne _ _).symm b

theorem unit_herm (i : Site L) (α : Kind) : (unitSeed i α).IsHermitian := by
  cases α with
  | none => exact other_herm i
  | some a => exact herm_ends i a

theorem spread_herm (t : View) (α : Kind) : (spread α t).IsHermitian :=
  herm_sum fun _ => unit_herm _ _

theorem actual_even_two (x y J : ℝ) (h : Triple) : Actual (evenTwo x y J h) :=
  Eventually.of_forall fun t => herm_sum fun α => herm_real
    (bicom_herm (unit_herm _ _) (spread_herm t α) _ _ _) _

theorem actual_even_three (x y J : ℝ) (h : Triple) : Actual (evenThree x y J h) := by
  have ht (t : View) (α β γ : Kind) : (tripleJet x y α β γ t).IsHermitian :=
    tricom_herm (unit_herm _ α) (spread_herm t β) (spread_herm t γ) _ _ _
  exact Eventually.of_forall fun t => herm_sum fun a => herm_real
    (((ht t none a a).add (ht t a none a)).add (ht t a a none)) _

end PlaneSpin
end Kitaev
