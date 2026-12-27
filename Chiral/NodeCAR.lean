module

public import Chiral.NodeAverage

/-!
# Clifford relations without any alias in the nodal box
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

theorem View.pin_in_box (t : View) (hr : 2*r < t.side) (hi : size i.1 ≤ r) (hj : size j.1 ≤ r)
    (h : t.pin i = t.pin j) : i = j := by
  have he := Wick.point_inj t.side h
  have hh : t.point i.1 = t.point j.1 := congrArg Prod.fst he
  have hs (u : Tile) (hu : size u ≤ r) :
      unwrap t.center (t.point u) r = t.signed u := by
    rw [t.point_eq]; exact unwrap_delta hr _ (by unfold signed; split <;> simpa [size] using hu)
  have hf : t.signed i.1 = t.signed j.1 := by rw [← hs _ hi,← hs _ hj,hh]
  apply Prod.ext
  · unfold signed at hf; split at hf <;> simpa using hf
  have hb : xor t.flip i.2 = xor t.flip j.2 := congrArg Prod.snd he
  cases t.flip <;> simp_all

def hit (i j : Strip) : ℂ := if i = j then 2 else 0

namespace Sample
variable (s : Sample x y)

abbrev legAt (i : Strip) := s.t.gammaAt s.k i

theorem leg_sq (i : Strip) : s.legAt i*s.legAt i = 1 := by
  rw [legAt,View.gammaAt,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    s.t.align_sq s.even s.flat,one_smul,((gamma_graded (legs s.t.side)).gen _).sq]

theorem car (hi : size i.1 ≤ s.span) (hj : size j.1 ≤ s.span) :
    s.legAt i*s.legAt j+s.legAt j*s.legAt i = hit i j • 1 := by
  by_cases h : i = j
  · rw [h,s.leg_sq,hit,ite_eq_left rfl,two_smul]
  have hh : s.t.pin i ≠ s.t.pin j := mt (s.t.pin_in_box (by have := s.span_lt; omega) hi hj) h
  rw [hit,ite_eq_right h,zero_smul]
  simp only [legAt,View.gammaAt,Matrix.smul_mul,Matrix.mul_smul,
    (gamma_graded (legs s.t.side)).skew _ _ hh,smul_neg,smul_smul]
  rw [mul_comm (s.t.align _ j),neg_add_cancel]

theorem base_mean : mean (plus s.R) s.base = 1 := by
  rw [mean,trace_mul_comm,both_plus s.support,s.plusR.2]

theorem base_comm (i : Strip) : Commute s.base (s.legAt i) :=
  (both_gamma (sector_herm s.k) _ (leg_sector _ _)).smul_right _

end Sample

end PlaneSpin
end Kitaev
