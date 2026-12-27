module

public import Chiral.Spin

/-!
# Local spin expressions at translated plane sites
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Filter Topology PlaneSpin SpinLimit WeakSpin Claim BulkCAR Paths
open scoped MatrixOrder

variable {Q : Input} {M e a F : ℝ} {X Y : Expr} {p q : Tile}

def translate (p : Tile) : Expr → Expr
  | .atom i => .atom ((p+i.1.1,i.1.2),i.2)
  | .one => .one
  | .scale z X => .scale z (translate p X)
  | .add X Y => .add (translate p X) (translate p Y)
  | .mul X Y => .mul (translate p X) (translate p Y)
  | .adj X => .adj (translate p X)

def based (t : View) (p : Tile) : View := ⟨t.side,t.point p,t.flip⟩

theorem translated_site (t : View) (p : Tile) (i : Strip) :
    (based t p).site i = t.site (p+i.1,i.2) := by
  unfold View.site View.point
  simp only [based,View.point,Prod.fst_add,Prod.snd_add,Int.cast_add]
  split <;> congr 1
  · exact sub_sub t.center ((p.1 : ZMod t.side),(p.2 : ZMod t.side))
      ((i.1.1 : ZMod t.side),(i.1.2 : ZMod t.side))
  · exact add_assoc t.center ((p.1 : ZMod t.side),(p.2 : ZMod t.side))
      ((i.1.1 : ZMod t.side),(i.1.2 : ZMod t.side))

theorem translated_eval (t : View) (p : Tile) (X : Expr) :
    (translate p X).eval t = X.eval (based t p) := by
  induction X with
  | atom i =>
    change σ (t.site (p+i.1.1,i.1.2)) i.2 = σ ((based t p).site i.1) i.2
    rw [translated_site]
    rfl
  | one => rfl
  | scale z X ih => rw [translate,Expr.eval,Expr.eval,ih]; rfl
  | add X Y ih ik => rw [translate,Expr.eval,Expr.eval,ih,ik]; rfl
  | mul X Y ih ik => rw [translate,Expr.eval,Expr.eval,ih,ik]; rfl
  | adj X ih => rw [translate,Expr.eval,Expr.eval,ih]; rfl

/-- An explicit uniform norm majorant. It is one for products of Pauli letters. -/
def weight : Expr → ℝ
  | .one | .atom _ => 1
  | .scale z X => ‖z‖ * weight X
  | .add X Y => weight X + weight Y
  | .mul X Y => weight X * weight Y
  | .adj X => weight X

theorem eval_weight (t : View) (X : Expr) : ‖X.eval t‖ ≤ weight X := by
  induction X with
  | atom i => exact (norm_σ _ _).le
  | one => rw [Expr.eval,norm_one,weight]
  | scale z X ih =>
    rw [Expr.eval,norm_smul,weight]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
  | add X Y ih ik => exact (norm_add_le _ _).trans (add_le_add ih ik)
  | mul X Y ih ik =>
    exact (norm_mul_le _ _).trans (mul_le_mul ih ik (norm_nonneg _) ((norm_nonneg _).trans ih))
  | adj X ih => rwa [Expr.eval,norm_star,weight]

theorem weight_nonneg (X : Expr) : 0 ≤ weight X :=
  (norm_nonneg _).trans (eval_weight ⟨2,0,false⟩ X)

end Clustering
end Kitaev
