module

public import Chiral.SamePath

/-!
# The normalized trace on the massless physical vacuum and its null waves
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Frequency
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B C X Y V W Z P : Op d}

open Coupled
variable {a b c : Axis} {R T H : Op d} {L G : Axis → Op d}

def averageState (P : Op d) := (P.trace)⁻¹ • P

theorem average_state (hp : IsStarProjection P) (hn : P ≠ 0) : State (averageState P) := by
  have ht := hp.nonneg.posSemidef
  have he : P.trace ≠ 0 := mt ht.trace_eq_zero_iff.mp hn
  refine ⟨ht.smul ?_,by rw [averageState,trace_smul,smul_eq_mul,inv_mul_cancel₀ he]⟩
  rw [trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq]
  exact (show (0:ℂ) ≤ (P.rank:ℂ)⁻¹ by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.zero_le_real]
    positivity)

omit [DecidableEq d] in
theorem average_fixed (hp : IsStarProjection P) : P * averageState P = averageState P := by
  rw [averageState,Matrix.mul_smul,hp.isIdempotentElem.eq]

omit [DecidableEq d] in
theorem mean_average (hp : IsStarProjection P) (V : Op d) :
    mean (averageState P) (P * V * P) = mean (averageState P) V := by
  rw [mean,mean,averageState,Matrix.smul_mul,Matrix.smul_mul,← mul_assoc,← mul_assoc,
    hp.isIdempotentElem.eq,trace_smul,trace_smul,trace_mul_cycle,hp.isIdempotentElem.eq]

omit [DecidableEq d] in
theorem Same.pair_mean (h : Same Z A B) (hp : IsStarProjection P) (hz : Z * P = P)
    (hx : Commute X P) (hy : Commute Y P) :
    mean (averageState P) (pairD X Y (P * A * P)) = mean (averageState P) (pairD X Y B) := by
  have he : P * A * P = P * B * P := by
    rw [← hz,← mul_assoc _ Z P,mul_assoc _ A Z,h.action,← mul_assoc _ B Z,mul_assoc _ Z P]
  rw [he,pair_sandwich hx hy,mean_average hp]

end Wick

namespace Wick
open Paths Majorana Coupled Patch FluxBound Frequency
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Site L} {p : Cell L}

variable {P V X : Obs L}

theorem vacuum_iff (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (hP : VacuumBlock g 1 1 P) :
    P * V = V ↔ sector g * V = V ∧ kinetic g * V = 0 := by
  rw [hP.2.2]
  apply and_congr_right
  intro hx
  have ht := congrArg (· * V) (kinetic_sector hL hl hg hp)
  rw [mul_assoc,hx,mul_assoc,hx,offsetH,sub_mul,Matrix.smul_mul,one_mul] at ht
  rw [ht,sub_eq_zero]

theorem vacuum_wave (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (hP : VacuumBlock g 1 1 P) {A : Obs L}
    {u : Axis → ℂ} (hw : Wave X (sector g) (kinetic g) A (linkAt (rails g) i) u) :
    Commute X P := by
  have he := (vacuum_iff hL hl hg hp hP).mp hP.1.isIdempotentElem.eq
  have hs : P * (X*P) = X*P := by
    rw [vacuum_iff hL hl hg hp hP,← mul_assoc,hw.sector.symm.eq,mul_assoc,he.1,
      ← mul_assoc,hw.null.symm.eq,mul_assoc,he.2,mul_zero]
    exact ⟨rfl,rfl⟩
  have ht := congrArg star hs
  rw [star_mul,star_mul,hw.herm,hP.1.isSelfAdjoint.star_eq,mul_assoc,hs] at ht
  exact ht

end Wick
end Kitaev
