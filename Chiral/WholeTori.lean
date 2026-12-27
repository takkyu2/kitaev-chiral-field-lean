module

public import Chiral.WholeState
public import Chiral.CyclicSpin

/-!
# Joint finite-volume approximation of the plane operators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {π : Expr → E →L[ℂ] E} {V W : E →L[ℂ] E} {Ω : E}

open Continuation Bloch
variable {x y m M e : ℝ} {K : Triple} {U : Stream T} {d : ℕ → ℝ}

theorem view_root (t : View) (h : t.center = 0) (hf : t.flip = false) (X : Expr) :
    X.eval t = X.eval ⟨t.side,0,false⟩ := by
  rcases t with ⟨l,p,a⟩
  change p = 0 at h
  change a = false at hf
  subst p a
  rfl

omit [CompleteSpace E] in
theorem from_tori (hu : Endpoint x y m K U d) {D : Label → E →L[ℂ] E}
    (h : ∀ i, Realizes π (lifted U i) (D i)) :
    FromTori Q x y m K d π D := by
  intro I ε hε
  choose X hx ha using fun i => h i _ hε
  refine ⟨X,fun i _ => hx i,?_⟩
  intro N
  have hh : ∀ᶠ n in cofinal, ∀ i ∈ I, ‖lifted U i n - (X i).eval (T.view n)‖ ≤ ε :=
    I.eventually_all.mpr fun i _ => ha i
  obtain ⟨n,hn,he⟩ := ((T.out.eventually (eventually_ge_atTop N)).and hh).exists
  obtain ⟨A,hA,hU,_⟩ := hu n
  refine ⟨T.L n,inferInstance,hn,(T.sample n).even,A,hA,?_⟩
  intro i hi
  have hb := he i hi
  rwa [lifted,hU,view_root _ (T.root n) (T.sample n).front] at hb

end BulkCAR
end Kitaev
