module

public import Chiral.WholeRelabel
public import Chiral.FixedSlice

/-!
# Integer-label contractions are exactly twisted momentum averages
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

theorem signed_grid (hl : Even L) (hi : PlaneSpin.size i.1 < L) (hj : PlaneSpin.size j.1 < L) :
    onGrid g V i j = 2 * sampleAvg L (kernel V i j) (SpinLimit.twistPoint g) := by
  change markSign g i * markSign g j * (2 * bundle (waveBasis L (twist g))
    (samples L (twist g) V) (Effective.side j.2 (point L j.1))
      (Effective.side i.2 (point L i.1))) = _
  rw [← mul_assoc,bundle_entry,Finset.mul_sum,sampleAvg,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have ha (u v x y a : ℂ) (hx : star x = x) :
      x*y*2*(v*a*star u) = 2*((y*v)*a*star (x*u)) := by rw [star_mul',hx]; ring
  rw [ha _ _ _ _ _ (mark_real _ _),signed_wave hl _ _ hj,signed_wave hl _ _ hi,kernel]
  simp only [star_div₀,star_natCast]
  change _ = 2 * ((eigenphase g false k.1 ^ j.1.1 * eigenphase g true k.2 ^ j.1.2) *
    samples L (twist g) V k j.2 i.2 *
    star (eigenphase g false k.1 ^ i.1.1 * eigenphase g true k.2 ^ i.1.2) / (L:ℂ)^2)
  ring

theorem kernel_cont (h : RegularSymbol V) (i j : Label) : Continuous (kernel V i j) :=
  ((SpinLimit.theta_cont _).mul (h _ _)).mul (SpinLimit.theta_cont _).star

end BulkCAR
end Kitaev
