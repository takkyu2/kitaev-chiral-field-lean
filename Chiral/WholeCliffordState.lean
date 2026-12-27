module

public import Chiral.WholeDouble

/-!
# The quasi-free state of the full Clifford family
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {D : Label → E →L[ℂ] E} {i j : Label}

theorem gamma_block (D : Label → E →L[ℂ] E) (w : E) (l : List Label) :
    ((l.map (majorana D)).prod (embed w)).fst = evenWord D l w := by
  match l with
  | [] => rw [evenWord]; rfl
  | [i] =>
    rw [evenWord]
    change star (D i) 0 = (0 : E →L[ℂ] E) w
    simp
  | i::j::l =>
    simp only [List.map_cons,List.prod_cons,evenWord]
    rw [← mul_assoc,mul_apply_eq_comp,gamma_pair]
    exact congrArg (star (D i) * D j) (gamma_block D w l)

theorem gamma_value (D : Label → E →L[ℂ] E) (Ω : E) (l : List Label) :
    inner ℂ (embed Ω) ((l.map (majorana D)).prod (embed Ω)) =
      inner ℂ Ω (evenWord D l Ω) := by
  change inner ℂ Ω ((l.map (majorana D)).prod (embed Ω)).fst +
    inner ℂ (0:E) ((l.map (majorana D)).prod (embed Ω)).snd = _
  rw [gamma_block,inner_zero_left,add_zero]

theorem clifford_of {Ω : E} {V : Effective.Symbol}
    (hu : ∀ i, D i ∈ unitary (E →L[ℂ] E))
    (hs : ∀ i j, i ≠ j → star (D i) * D j = -(star (D j) * D i))
    (hw : ∀ l, inner ℂ Ω (evenWord D l Ω) = QuasiFree.wick (pairing V) l) :
    Clifford D Ω V :=
  ⟨fun i => ⟨majorana_star _ _,majorana_square (hu i)⟩,
    fun i j h => majorana_anti (hu i) (hs i j h),fun l => (gamma_value D Ω l).trans (hw l)⟩

end BulkCAR
end Kitaev
