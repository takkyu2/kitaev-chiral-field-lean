module

public import Chiral.CubicBand
public import Chiral.SpinInverse
public import Chiral.PeriodicCoefficient

/-!
# A positive two-sided certificate for the physical periodic cubic coefficient
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency
open scoped MatrixOrder

theorem spin_band (hL : 10^430 ≤ L) (hl : Even L) {g : Gauge L}
    (hg : nflux g = 0) (hp : periodic g) {Q : Obs L} (hQ : VacuumBlock g 1 1 Q)
    {i : Site L} {f : Site L → ℝ} (hf : Silent i f) :
    488 < 2 * spinValue g Q f i ∧ 2 * spinValue g Q f i < 928 := by
  have hb := (by decide +kernel : 2^246 ≤ (10:ℕ)^430).trans hL
  have hs := (by decide +kernel : 2 ≤ (10:ℕ)^430).trans hL
  have h := (vacuum_iff hs hl hg hp hQ).mp hQ.1.isIdempotentElem.eq
  have ht : kinetic g * averageState Q = 0 := by
    rw [averageState,Matrix.mul_smul,h.2,smul_zero]
  have hq : sector g * averageState Q = averageState Q := by
    rw [averageState,Matrix.mul_smul,h.1]
  exact Bath.Col.star_band (physical_system hb hl hg hp hf)
    (link_clifford (rail_legs hp) hs i) (average_state hQ.1 hQ.2.1) ht hq
    (fun a => (physical_inverse hb hl hg hp hf a).1)
    (fun a => Bath.physical_ladder hL hl hg hp hQ hf a)

theorem finite_cubic (hL : 10^430 ≤ L) (h6 : 6 ∣ L) :
    ∃ (g : Gauge L) (Q : Obs L), nflux g = 0 ∧ periodic g ∧ VacuumBlock g 1 1 Q ∧
      ∀ i : Site L, ∃ f k l, Silent i f ∧ Drive i f k x ∧ Drive i f l y ∧
        let X := induce (rails g) f k
        let Y := induce (rails g) f l
        Commute X Q ∧ Commute Y Q ∧
        readout Q X Y (spinThree i) = 3 * Complex.I ∧
        readout Q X Y (spinPaths g i) =
          ((2 * spinValue g Q f i:ℝ):ℂ) * readout Q X Y (spinThree i) ∧
        488 < 2 * spinValue g Q f i ∧ 2 * spinValue g Q f i < 928 := by
  have hb := (by decide +kernel : 2^246 ≤ (10:ℕ)^430).trans hL
  have hl := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans h6)
  obtain ⟨g,Q,_,hg,hp,hQ,_,_,hv,_⟩ := periodic_coefficient hb h6
  refine ⟨g,Q,hg,hp,hQ,fun i => ?_⟩
  obtain ⟨f,k,l,hf,hk,hj,ha,hb,hc,hd⟩ := hv i
  exact ⟨f,k,l,hf,hk,hj,ha,hb,hc,hd,spin_band hL hl hg hp hQ hf⟩

end Defect
end Kitaev
