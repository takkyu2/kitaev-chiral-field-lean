module

public import Chiral.CellPolynomial

/-!
# The physical spin path with the field and off-colour exchange at first order
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

structure Drive where
  K : Triple
  J : ℝ
  field : Triple
  κ : ℝ
  base : Triple
  mass : ℝ
  second : Triple

namespace Drive

def start (d : Drive) : SitePath L := frozen d.base 0 0 d.mass
def finish (d : Drive) : SitePath L := frozen d.K d.J d.field d.κ
def linear (d : Drive) : SitePath L := frozen (fun _ => d.J) d.J d.field 0
def pairTerm (d : Drive) : SitePath L := frozen d.second 0 0 0
def cubic (d : Drive) : SitePath L :=
  d.finish + (-(d.start + (d.linear + d.pairTerm)))

def path (d : Drive) : SitePath L :=
  d.start + timed (d.linear + timed (d.pairTerm + timed d.cubic))

def bill (d : Drive) :=
  let x := strength d.base 0 0 d.mass
  let y := strength (fun _ => d.J) d.J d.field 0
  let z := strength d.second 0 0 0
  let u := strength d.K d.J d.field d.κ + (x + (y+z))
  let q := z+(u+u)
  let w := y+(q+q)
  x+(w+w)

theorem regular (d : Drive) (hL : 2 ≤ L) : Regular (d.path : SitePath L) d.bill := by
  have hx := regular_frozen hL d.base 0 0 d.mass
  have hy := regular_frozen hL (fun _ => d.J) d.J d.field 0
  have hz := regular_frozen hL d.second 0 0 0
  have hu := (regular_frozen hL d.K d.J d.field d.κ).add (hx.add (hy.add hz)).neg
  exact hx.add (hy.add (hz.add hu.timed).timed).timed

theorem zero (d : Drive) :
    put d.path 0 = spinH d.base 0 0 d.mass L := by
  simp only [put,path,timed,Pi.add_apply,Pi.zero_apply,Complex.ofReal_zero,zero_smul,add_zero]
  simp only [start,frozen,spinH,Kitaev.H,chirality,Propagation.center,Site,Fintype.sum_prod_type,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.smul_sum]

theorem one (d : Drive) :
    put d.path 1 = spinH d.K d.J d.field d.κ L := by
  have he (p : Cell L) : d.path p 1 = d.finish p 1 := by
    simp only [path,timed,cubic,Pi.add_apply,Pi.neg_apply,Complex.ofReal_one,one_smul]
    abel
  rw [put]
  simp only [Pi.one_apply,he,finish,frozen,spinH,Kitaev.H,chirality,Propagation.center,Site,Fintype.sum_prod_type,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.smul_sum]

end Drive

end Thermal
end Kitaev
