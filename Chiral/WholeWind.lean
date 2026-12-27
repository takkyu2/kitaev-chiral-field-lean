module

public import Chiral.WholeLoops

/-!
# Values of the correcting circuits in any flat gauge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective FluxBound
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

theorem gauge_turn (he : Even L) (hg : nflux g = 0) (p : Cell L) (a : Bool) (n : ℕ) :
    gaugePhase g (p+lineCell L a n) = gaugePhase g p * twist g a ^ n *
      ∏ t ∈ Finset.range n, sg (g (p+lineCell L a t,a)) := by
  induction n with
  | zero =>
    have h : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    simp [h]
  | succ n ih =>
    rw [line_succ,← add_assoc,gauge_step he hg,ih,pow_succ,Finset.prod_range_succ,route]
    ring

theorem same_circuit (he : Even L) (hg : nflux g = 0) (p : Cell L) (a : Bool) :
    winding g p a = wind g a := by
  have h := gauge_turn he hg p a L
  have hz : lineCell L a L = 0 := by cases a <;> simp [lineCell]
  rw [hz,add_zero,twist_pow he] at h
  change _ = _ * winding g p a at h
  have hn : gaugePhase g p ≠ 0 := norm_ne_zero_iff.mp (by rw [gauge_unit]; norm_num)
  apply mul_left_cancel₀ (mul_ne_zero hn (show wind g a ≠ 0 from
    fun h' => by simpa [h'] using wind_sq g a))
  rw [← h,mul_assoc,← sq,wind_sq,mul_one]

def signedWind (g : Gauge L) (a : Bool) (z : ℤ) := if z < 0 then wind g a else 1
def markSign (g : Gauge L) (i : Label) := signedWind g false i.1.1 * signedWind g true i.1.2

omit [NeZero L] in
theorem mark_real (g : Gauge L) (i : Label) : star (markSign g i) = markSign g i := by
  simp [markSign,signedWind,wind,star_prod,sg_star,apply_ite star]

theorem lap_value (he : Even L) (hg : nflux g = 0) (p : Cell L) (a : Bool) (z : ℤ) :
    lap p a z * sector g = signedWind g a z • sector g := by
  unfold lap signedWind
  split
  · rw [around_sector,same_circuit he hg]
  rw [one_mul,one_smul]

theorem loops_value (he : Even L) (hg : nflux g = 0) (i : Label) :
    loops L i * sector g = markSign g i • sector g := by
  rw [loops,mul_assoc,lap_value he hg,Matrix.mul_smul,lap_value he hg,smul_smul,
    markSign,mul_comm (signedWind g true _)]

end BulkCAR
end Kitaev
