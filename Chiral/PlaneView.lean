module

public import Chiral.PlaneMask

/-!
# Pointed finite tori in either orientation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter
open scoped MatrixOrder

variable {i j : Strip} {p q : Tile} {a b : Axis} {z w : ℂ}
variable {u v l : List Letter}

def large : Filter View := comap View.side atTop

theorem eventually_large (k : ℕ) : ∀ᶠ t in large, k ≤ t.side :=
  (eventually_ge_atTop k).comap _

namespace View
variable (t : View)

def face (r : Tile) : Cell t.side :=
  if t.flip then t.point r - diagStep else t.point r
def op (l : List Letter) : Obs t.side := (l.map t.atom).prod
def chain (l : List Link) : Obs t.side := (l.map fun e => arm (t.site (e.1,false)) e.2).prod

theorem neighbor (r : Tile) (a : Axis) :
    t.site (r+shift a,true) = nbr (t.site (r,false)) a := by
  cases h : t.flip <;> fin_cases a <;>
    simp [site,point,h,shift,nbr,offset,Prod.ext_iff] <;> abel

theorem op_edge (r : Tile) (a : Axis) : t.op (edge r a) = arm (t.site (r,false)) a := by
  simp [op,atom,edge,arm,t.neighbor]

theorem op_three (i : Strip) : t.op (onsite i) = Complex.I • (1:Obs t.side) := by
  simp only [op,atom,onsite,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [← mul_assoc,show (1:Axis) = 0+1 by decide,σ_cyclic,Matrix.smul_mul]
  change Complex.I • (σ (t.site i) 2 * σ (t.site i) 2) = _
  rw [σ_sq]

theorem op_append (u v : List Letter) : t.op (u++v) = t.op u*t.op v := by
  simp [op]

theorem chain_append (u v : List Link) : t.chain (u++v) = t.chain u*t.chain v := by
  simp [chain]

theorem charge_pick (m : Cell t.side → Bit) (x : Letter) :
    charge m (t.site x.1) x.2 = pick (m ∘ t.face) x := by
  rcases x with ⟨⟨⟨r,s⟩,b⟩,a⟩
  cases h : t.flip <;> cases b <;> fin_cases a <;>
    simp [charge,pick,faces,corners,origin,shift,site,face,point,h,endpoints,diagStep,ex,ey,
      Prod.mk_add_mk] <;>
    solve | (apply congrArg m; ext <;> simp; abel) | (apply congrArg₂ (· + ·) <;> apply congrArg m <;> ext <;> simp <;> abel) |
      (rw [add_comm]; apply congrArg₂ (· + ·) <;> apply congrArg m <;> ext <;> simp <;> abel)

end View

end PlaneSpin
end Kitaev
