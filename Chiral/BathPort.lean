module

public import Chiral.BathFrame

/-!
# One finite ladder for each physical edge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

variable {C : Cell L → Op d} {q : Bool → Family} {T P R A E : Op d}

theorem port_close (h : Modes T R P C) (hq : ∀ s, Basis L s (q s)) :
    ‖annihilator C - port (ladder C q)‖ ≤ 2 / 10^10 := by
  have he (s : Bool) :
      ‖innerLeg C s - scalar (chain s).first • lift C s (q s 0)‖ ≤ 1 / 10^10 := by
    rw [innerLeg,← lift_real,← lift_sub]
    exact (h.norm_lift _ _).trans (hq s).first
  let p := scalar plusChain.first • lift C false (q false 0)
  let u := scalar minusChain.first • lift C true (q true 0)
  have ht : port (ladder C q) = star p + u := by
    dsimp only [p]
    rw [star_smul,star_trivial]
    rfl
  rw [ht,annihilator,show star (innerLeg C false) + innerLeg C true - (star p + u) =
    star (innerLeg C false - p) + (innerLeg C true - u) by rw [star_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_star]
  exact (add_le_add (he false) (he true)).trans (by norm_num)

theorem finite_ladder (hL : 10^430 ≤ L) (h : Modes T R P C)
    (he : ‖edgeAnnihilator A E - annihilator C‖ ≤ 4/L) :
    ∃ D, Frame T R P D ∧ ‖edgeAnnihilator A E - port D‖ ≤ 1 / 10^9 := by
  choose q hq using exists_basis hL
  have hh : 4/(L:ℝ) ≤ 1/10^10 := by
    rw [div_le_iff₀ (Lpos L)]
    linarith [large hL]
  refine ⟨_,frame h hq,(norm_sub_le_norm_sub_add_norm_sub _ (annihilator C) _).trans ?_⟩
  exact (add_le_add (he.trans hh) (port_close h hq)).trans (by norm_num)

open Paths Coupled Frequency

theorem physical_ladder (hL : 10^430 ≤ L) (hl : Even L) {g : Gauge L}
    (hg : nflux g = 0) (hp : periodic g) {Q : Obs L} (hQ : VacuumBlock g 1 1 Q)
    (hf : Silent i f) (a : Axis) :
    ∃ D, Frame (kinetic g) (averageState Q) (sector g) D ∧
      ‖edgeAnnihilator (pivot g f i) (linkAt (rails g) i a) - port D‖ ≤ 1 / 10^9 := by
  have h := physical_channels ((by decide +kernel : 2 ≤ (10:ℕ)^430).trans hL) hl hg hp hQ hf a
  exact finite_ladder hL h.1 h.2

end Bath

end Defect
end Kitaev
