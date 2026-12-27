module

public import Chiral.PlaneExpand

/-!
# Plane bond products in the physical input of the local response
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


namespace Sample
variable (s : Sample x y)

abbrev feed (X : Obs s.t.side) := Soft.input s.k s.t.center X
abbrev base := both (sector s.k)

theorem feed_comm {X : Obs s.t.side} (h : Commute X (sector s.k)) :
    s.feed X = s.expand (X*sector s.k) := by
  rw [feed,Soft.input,compressAt,← h.eq,mul_assoc,(sector_proj _).isIdempotentElem.eq]

theorem feed_smul (z : ℂ) (X : Obs s.t.side) : s.feed (z • X) = z • s.feed X := by
  rw [feed,feed,Soft.input,Soft.input,compressAt,compressAt,Matrix.mul_smul,Matrix.smul_mul,map_smul]

theorem feed_zero {X : Obs s.t.side} (h : Kitaev.flat s.t.side * X * Kitaev.flat s.t.side = 0) :
    s.feed X = 0 := by
  have hf := flat_sector s.big s.flat
  have ht := congrArg star hf
  rw [star_mul,(sector_herm _).star_eq,(flat_proj _).isSelfAdjoint.star_eq] at ht
  have hh : compressAt s.k X = 0 := by
    have hv := congrArg (fun A => sector s.k * A * sector s.k) h
    rwa [mul_zero,zero_mul,← mul_assoc,← mul_assoc,ht,mul_assoc _ (Kitaev.flat _),hf] at hv
  rw [feed,Soft.input,hh,map_zero]

theorem feed_step (e : Link) (l : List Link) :
    s.feed (s.t.chain (e::l)) =
      s.expand (arm (s.t.site (e.1,false)) e.2 * sector s.k) * s.feed (s.t.chain l) := by
  rw [s.feed_comm (s.chain_sector _),s.feed_comm (s.chain_sector _),← map_mul,mul_assoc,
    ← mul_assoc (sector _),← (s.chain_sector l).eq,mul_assoc _ (sector _) (sector _),
    (sector_proj _).isIdempotentElem.eq,← mul_assoc]
  rfl

theorem feed_chain (l : List Link) :
    ∀ᶠ s in plane x y, s.feed (s.t.chain l) =
      (-Complex.I)^l.length • (s.mon (taps l)*s.base) := by
  induction l with
  | nil =>
    filter_upwards with s
    simpa [taps,mon,base] using s.input_nil
  | cons e l ih =>
    filter_upwards [ih,plane_large (2*size e.1+2),plane_large (2*size (e.1+shift e.2)+2)]
      with s hs h₁ h₂
    rw [s.feed_step,s.extend_edge e h₁ h₂,hs,taps_cons,s.mon_append,List.length_cons,
      pow_succ',Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have hp := (Soft.both_proj (sector_proj s.k)).isIdempotentElem.eq
    rw [mul_assoc (s.mon (ends e)),← mul_assoc (both (sector s.k)),(s.mon_comm _).eq,
      mul_assoc _ (both (sector s.k)),base,hp,mul_assoc]

end Sample

end PlaneSpin
end Kitaev
