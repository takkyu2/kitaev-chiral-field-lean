module

public import Chiral.PlaneEnergy

/-!
# Local test vectors modulo eventual spin identities
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace GNS
open Filter Frequency Paths WeakSpin SpinLimit
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {Q : Input} {h : Common Q} {X Y Z : Expr} {z : ℂ}

abbrev Sections (Q : Input) := (w : Reading Q) → Obs w.t.side

def sections (Q : Input) : Submodule ℂ (Sections Q) where
  carrier := {f | ∃ X : Expr, ∀ᶠ w in readings Q, f w = X.eval w.t}
  zero_mem' := ⟨Expr.zero,Eventually.of_forall (fun w => by simp [Expr.zero,Expr.eval])⟩
  add_mem' := by
    rintro f g ⟨X,hX⟩ ⟨Y,hY⟩
    refine ⟨X.add Y,?_⟩
    filter_upwards [hX,hY] with w hx hy
    rw [Pi.add_apply,hx,hy,Expr.eval]
  smul_mem' := by
    rintro c f ⟨X,hX⟩
    refine ⟨X.scale c,?_⟩
    filter_upwards [hX] with w hx
    rw [Pi.smul_apply,hx,Expr.eval]

/-- A separate type avoids inheriting the product topology on finite-volume operators. -/
def LocalVec {Q : Input} (_h : Common Q) : Type := ↥(sections Q)

instance : AddCommGroup (LocalVec h) := inferInstanceAs (AddCommGroup ↥(sections Q))
instance : Module ℂ (LocalVec h) := inferInstanceAs (Module ℂ ↥(sections Q))

def values (h : Common Q) : LocalVec h →ₗ[ℂ] Sections Q := (sections Q).subtype

def localVec (h : Common Q) (X : Expr) : LocalVec h :=
  (⟨fun w => X.eval w.t,X,Eventually.of_forall fun _ => rfl⟩ : ↥(sections Q))

theorem values_local (h : Common Q) (X : Expr) (w : Reading Q) :
    values h (localVec h X) w = X.eval w.t := rfl

theorem represent (x : LocalVec h) :
    ∃ X : Expr, ∀ᶠ w in readings Q, values h x w = X.eval w.t :=
  (show ↥(sections Q) from x).property

theorem values_inj (h : Common Q) : Function.Injective (values h) :=
  (sections Q).subtype_injective

def D (h : Common Q) : LocalVec h →ₗ[ℂ] LocalVec h where
  toFun := fun x => (⟨fun w => bracket (Q.H w.t.side) (values h x w),by
    obtain ⟨X,hX⟩ := represent x
    refine ⟨derivation Q X,?_⟩
    filter_upwards [hX,large_commutator Q X] with w hx hw
    rw [hx,hw]⟩ : ↥(sections Q))
  map_add' := by
    intro x y
    apply values_inj h
    funext w
    change bracket (Q.H w.t.side) (values h (x+y) w) = bracket (Q.H w.t.side) (values h x w) + bracket (Q.H w.t.side) (values h y w)
    rw [map_add,Pi.add_apply,bracket,bracket,bracket,mul_add,add_mul]; abel
  map_smul' := by
    intro c x
    apply values_inj h
    funext w
    change bracket (Q.H w.t.side) (values h (c • x) w) = c • bracket (Q.H w.t.side) (values h x w)
    rw [map_smul,Pi.smul_apply,bracket,bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem values_D (x : LocalVec h) (w : Reading Q) :
    values h (D h x) w = bracket (Q.H w.t.side) (values h x w) := rfl

theorem represent_D {x : LocalVec h}
    (hX : ∀ᶠ w in readings Q, values h x w = X.eval w.t) :
    ∀ᶠ w in readings Q, values h (D h x) w = (derivation Q X).eval w.t := by
  filter_upwards [hX,large_commutator Q X] with w hx hw
  rw [values_D,hx,hw]

end GNS
end Kitaev
