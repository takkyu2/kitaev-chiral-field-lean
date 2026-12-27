module

public import Chiral.PlaneRadius
public import Chiral.PlaneLive

/-!
# Lifting each local bond to the common even Clifford representation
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


theorem paired_extend {n d : Type} [Fintype d] [DecidableEq d]
    {C : n → Op d} (h : Legs C) {i j r : n} (hi : i ≠ r) (hj : j ≠ r) :
    extend (h.unit r) (star (C i) * C j) = gamma C i * gamma C j := by
  have he := h.dual.skew r i hi.symm
  simp only [Pi.star_apply,star_star] at he
  have hb : dress (C r) (star (C i)*C j) = C i * star (C j) := by
    rw [dress,← mul_assoc,he,neg_mul,mul_assoc _ (star (C r)),h.skew _ _ hj.symm,
      mul_neg,neg_neg,mul_assoc,mul_assoc,(h.unit r).2,mul_one]
  rw [extend_apply,gamma_prod,hb]

namespace Sample
variable (s : Sample x y)

abbrev expand := extend ((legs s.t.side).unit (.inl (far s.t.center)))

theorem extend_odd (hi : 2*size i.1+2 ≤ s.t.side) (hj : 2*size j.1+2 ≤ s.t.side) :
    s.expand (star (s.t.odd s.k i)*s.t.odd s.k j) = s.t.gammaAt s.k i*s.t.gammaAt s.k j := by
  simp only [View.odd,View.gammaAt,expand,star_smul,s.t.align_real s.even s.flat,
    Matrix.smul_mul,Matrix.mul_smul,map_smul,paired_extend (legs _) (s.t.out i hi) (s.t.out j hj)]

theorem extend_sector : s.expand (sector s.k) = both (sector s.k) := by
  rw [expand,extend_apply,dress,(leg_sector _ _).eq,mul_assoc,((legs s.t.side).unit _).2,mul_one]
  rfl

theorem mon_comm (l : List Strip) : Commute (both (sector s.k)) (s.mon l) :=
  word_commute (l := l) (f := s.t.gammaAt s.k) fun _i _ =>
    (both_gamma (sector_herm s.k) _ (leg_sector _ _)).smul_right _

theorem input_nil : Soft.input s.k s.t.center (s.t.chain []) = both (sector s.k) := by
  simp only [Soft.input,View.chain,List.map_nil,List.prod_nil,Shell.compressAt,mul_one,
    (sector_proj _).isIdempotentElem.eq]
  exact s.extend_sector

theorem extend_edge (e : Link)
    (h₁ : 2*size e.1+2 ≤ s.t.side) (h₂ : 2*size (e.1+shift e.2)+2 ≤ s.t.side) :
    s.expand (arm (s.t.site (e.1,false)) e.2 * sector s.k) =
      (-Complex.I) • (s.mon (ends e) * both (sector s.k)) := by
  rw [← s.t.odd_bond s.even s.flat,Matrix.smul_mul,map_smul,map_mul,s.extend_odd h₁ h₂,s.extend_sector]
  simp [mon,ends]

end Sample

end PlaneSpin
end Kitaev
