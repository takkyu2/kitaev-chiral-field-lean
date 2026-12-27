module

public import Chiral.Duo

/-!
# Adjoint stability of paired spin tests
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}

theorem op_star (t : View) (l : List Letter) : star (t.op l) = t.op l.reverse := by
  induction l with
  | nil => simp [View.op]
  | cons i l ih =>
    rw [List.reverse_cons,View.op_append,show t.op (i::l) = t.op [i]*t.op l from t.op_append [i] l,
      star_mul,ih]
    have he : t.op [i] = σ (t.site i.1) i.2 := by simp [View.op,View.atom]
    rw [he,(σ_hermitian _ _).isSelfAdjoint.star_eq]

def adjTest (F : Tests d) : Tests d := fun n z =>
  { toFun := fun X => star (F n z (star X))
    map_add' := by intros; simp
    map_smul' := by intros; simp }

theorem Matches.adjoint (ha : Matches A) : Matches (fun n z => star (A n z)) := by
  obtain ⟨a,hp,h⟩ := ha.bound
  refine ⟨⟨a,hp,fun n z => by rw [norm_star]; exact h n z⟩,?_⟩
  intro F hf
  obtain ⟨c,hc,hc'⟩ := hf.1
  have hd : Agrees (adjTest F) := by
    refine ⟨⟨c,hc,fun n z X => ?_⟩,fun l => ?_⟩
    · change ‖star (F n z (star X))‖ ≤ _
      rw [norm_star]
      simpa only [norm_star] using hc' n z (star X)
    have he : deltaTest (adjTest F) (letters d l) =
        fun n => star (deltaTest F (letters d l.reverse) n) := by
      funext n
      simp [deltaTest,letters,adjTest,op_star]
    rw [he]
    simpa only [star_zero] using (hf.2 l.reverse).star
  have he : deltaTest F (fun n z => star (A n z)) =
      fun n => star (deltaTest (adjTest F) A n) := by
    funext n
    simp [deltaTest,adjTest]
  rw [he]
  simpa only [star_zero] using (ha.test hd).star

end SpinLimit
end Kitaev
