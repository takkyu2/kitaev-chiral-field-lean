module

public import Chiral.ChannelCAR

/-!
# The two cyclic channels on the actual periodic spin space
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

variable {T P R : Op d} {C : Cell L → Op d}

def innerLeg (C : Cell L → Op d) (s : Bool) := lift C s 1
def edgeAnnihilator (A E : Op d) := (2:ℝ)⁻¹ • (A - A*E)
def annihilator (C : Cell L → Op d) :=
  star (innerLeg C false) + innerLeg C true

omit [Fintype d] [DecidableEq d] in
theorem split_one (C : Cell L → Op d) :
    make C 1 = innerLeg C false + innerLeg C true := by
  have h (k : Cell L) : (1:ℂ) = source false 1 k + source true 1 k := by
    simp [source,channel]
    ring
  rw [innerLeg,innerLeg,lift,lift,make,make,make,← smul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Pi.one_apply,h,add_smul]

omit [Fintype d] [DecidableEq d] in
theorem split_weight (C : Cell L → Op d) :
    make C weightV = innerLeg C false - innerLeg C true := by
  have h (k : Cell L) : weightV k = source false 1 k - source true 1 k := by
    simp [source,channel]
    ring
  rw [innerLeg,innerLeg,lift,lift,make,make,make,← smul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [h,sub_smul]

theorem local_d [Nonempty d] (hu : Legs U) (hf : Silent i f) (a : Axis) :
    ‖edgeAnnihilator (arrow U f i) (linkAt U i a) - annihilator (create U f i a)‖ ≤ 4/L := by
  have ha := local_A hu hf a
  have hb := local_B hu hf a
  let C := create U f i a
  let A := arrow U f i
  let B := signAt i • arrow U f (nbr i a)
  let X := A - (make C 1 + star (make C 1))
  let Y := B - Complex.I • (make C weightV - star (make C weightV))
  have ht : A * linkAt U i a = (-Complex.I) • B := by
    rw [hf.link hu,Matrix.mul_smul,← mul_assoc,show A * arrow U f i = 1 from
      (spoke_reflect hu hf.2.1 hf.2.2.1).sq,one_mul]
    simp only [B,smul_smul]
  have he : edgeAnnihilator A (linkAt U i a) - annihilator C =
      (2:ℝ)⁻¹ • (X + Complex.I • Y) := by
    rw [edgeAnnihilator,ht,neg_smul,sub_neg_eq_add,annihilator]
    dsimp only [X,Y]
    rw [split_one,split_weight,star_sub,star_add,smul_sub Complex.I,smul_smul Complex.I Complex.I,
      Complex.I_mul_I,neg_smul,one_smul]
    module
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have hy : ‖Complex.I • Y‖ ≤ 4/L := by rw [norm_smul,Complex.norm_I,one_mul]; exact hb
  have hx : ‖X‖ ≤ 4/L := ha
  linarith only [hx,hy,norm_add_le X (Complex.I • Y)]

open Paths Coupled Frequency

theorem physical_channels (hL : 2 ≤ L) (hl : Even L) {g : Gauge L}
    (hg : nflux g = 0) (hp : periodic g) {Q : Obs L} (hQ : VacuumBlock g 1 1 Q)
    (hf : Silent i f) (a : Axis) :
    let C := create (rails g) f i a
    Modes (kinetic g) (averageState Q) (sector g) C ∧
      ‖edgeAnnihilator (pivot g f i) (linkAt (rails g) i a) - annihilator C‖ ≤ 4/L := by
  have h := ((vacuum_iff hL hl hg hp hQ).mp hQ.1.isIdempotentElem.eq).2
  have hv : kinetic g * averageState Q = 0 := by
    rw [averageState,Matrix.mul_smul,h,smul_zero]
  exact ⟨modes_exist (rail_legs hp) hf (kinetic_pos hl hg hp) hv (sector_herm _) (rail_comm g) a,
    local_d (rail_legs hp) hf a⟩

end Bath

end Defect
end Kitaev
