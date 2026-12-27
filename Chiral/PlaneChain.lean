module

public import Chiral.PlaneMonomial
public import Chiral.PlaneLinks

/-!
# Representing planar bond products inside the graded representation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}

open Topology
variable {s : Sample x y} {m n : ℕ}


def ends (e : Link) : List Strip := [(e.1,false),(e.1+shift e.2,true)]
def taps (l : List Link) := (l.map ends).flatten

theorem taps_cons (e : Link) (l : List Link) : taps (e::l) = ends e ++ taps l := rfl

theorem tint_taps (l : List Link) : tint (taps l) = (-1:ℂ)^l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [taps_cons,tint_append,ih,List.length_cons,pow_succ,mul_comm]
    simp [tint,ends,colorSign]

theorem odd_comm (k : Gauge t.side) (i : Strip) : Commute (t.odd k i) (sector k) :=
  (leg_sector _ _).smul_left _

theorem arm_sector (hl : Even t.side) (hg : nflux k = 0) (p : Tile) (a : Axis) :
    Commute (arm (t.site (p,false)) a) (sector k) := by
  let X := (-Complex.I) • (star (t.odd k (p,false))*t.odd k (p+shift a,true))
  have he : X * sector k = arm (t.site (p,false)) a * sector k := t.odd_bond hl hg p a
  have hu : Commute (star (t.odd k (p,false))) (sector k) := by
    have hv := congrArg star (odd_comm (t := t) k (p,false)).eq
    rw [star_mul,star_mul,(sector_herm _).star_eq] at hv
    exact hv.symm
  have hc : Commute X (sector k) := (hu.mul_left (odd_comm _ _)).smul_left _
  have ht : sector k * (arm (t.site (p,false)) a * sector k) =
      arm (t.site (p,false)) a * sector k := by
    rw [← he,← mul_assoc,← hc.eq,mul_assoc,(sector_proj k).isIdempotentElem.eq]
  have hv := congrArg star ht
  rw [star_mul,star_mul,(arm_reflect _ _).herm.star_eq,(sector_herm _).star_eq,mul_assoc,ht] at hv
  exact hv

namespace Sample
variable (s : Sample x y)

theorem chain_sector (l : List Link) : Commute (s.t.chain l) (sector s.k) :=
  (word_commute (f := fun e : Link => arm (s.t.site (e.1,false)) e.2)
    (l := l) fun e _ => (arm_sector s.even s.flat e.1 e.2).symm).symm

theorem mon_pair (i j : Strip) (X : Obs s.t.side) :
    s.mon [i,j] * plus X = plus (star (s.t.odd s.k i)*s.t.odd s.k j*X) := by
  simp only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    View.gammaAt,View.odd,star_smul,s.t.align_real s.even s.flat,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,gamma_prod,plus,fromBlocks_multiply,mul_zero,add_zero,zero_mul,fromBlocks_smul,smul_zero]

theorem mon_edge (e : Link) {X : Obs s.t.side} (hX : sector s.k*X = X) :
    (-Complex.I) • (s.mon (ends e)*plus X) = plus (arm (s.t.site (e.1,false)) e.2 * X) := by
  have he := s.t.odd_bond s.even s.flat e.1 e.2
  have hh := congrArg (· * X) he
  rw [mul_assoc,hX,mul_assoc,hX,Matrix.smul_mul] at hh
  rw [ends,mon_pair,← hh]
  simp only [plus,fromBlocks_smul,smul_zero]

end Sample

end PlaneSpin
end Kitaev
