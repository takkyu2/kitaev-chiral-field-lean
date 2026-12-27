module

public import Chiral.StreamExpect
public import Chiral.WholeClifford

/-!
# All signed legs in the same physical representation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin FluxBound Matter
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {π : Expr → E →L[ℂ] E} {V W : E →L[ℂ] E} {Ω : E}

open Continuation
variable {U : Stream T} {i j : Label} {d : ℕ → ℝ}

def lifted (U : Stream T) (i : Label) : Stream T := fun n => dress (U n) (leg (T.L n) i)

structure Carries (U : Stream T) (d : ℕ → ℝ) : Prop where
  unit : ∀ n, U n ∈ unitary (Obs (T.L n))
  loc : ∀ n, LocalMap (U n) d
  string : ∀ n, Majorana.Legs (Effective.stringLeg (L := T.L n))

theorem Carries.leg_unit (h : Carries U d) (i : Label) (n : ℕ) :
    lifted U i n ∈ unitary (Obs (T.L n)) :=
  dress_unit (h.unit n) (unit_leg (h.string n) i)

theorem Carries.leg_skew (h : Carries U d) (hne : i ≠ j) :
    ∀ᶠ n in cofinal, star (lifted U i n) * lifted U j n =
      -(star (lifted U j n) * lifted U i n) := by
  filter_upwards [T.out.eventually (eventual_site hne)] with n hn
  simp only [lifted,dress_star,← dress_mul (h.unit n),skew_leg (h.string n) hn]
  simp [dress]

theorem Carries.tail (h : Carries U d) (i : Label) :
    BoundedTail (lifted U i) (extent i) d := by
  refine transport_tail h.unit h.loc (fun n => CStarRing.norm_of_mem_unitary
    (unit_leg (h.string n) i)) ?_
  exact (T.out.eventually (eventually_gt_atTop (size i.1))).mono fun _ hn => loc_leg hn

theorem Carries.lift (h : Carries U d) (hd : Display T π) :
    ∃ D : Label → E →L[ℂ] E,
      (∀ i, D i ∈ unitary (E →L[ℂ] E)) ∧
      (∀ i j, i ≠ j → star (D i) * D j = -(star (D j) * D i)) ∧
      LocalLegs π D d ∧ ∀ i, Realizes π (lifted U i) (D i) := by
  choose D hD using fun i => from_local hd (h.tail i).approx
  refine ⟨D,fun i => Realizes.unitary hd (hD i) (h.leg_unit i),?_,?_,hD⟩
  · exact fun i j hij => Realizes.skew hd (hD i) (hD j) (unit_control (h.leg_unit i))
      (unit_control (h.leg_unit j)) (h.leg_skew hij)
  exact fun i => Realizes.tail hd (hD i) (h.tail i)

end BulkCAR
end Kitaev
