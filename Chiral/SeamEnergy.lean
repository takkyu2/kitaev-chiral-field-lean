module

public import Chiral.OneFlip
public import Chiral.ValueBound

/-!
# Identifying the dressed signed hopping with the physical periodic gauge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid Paths FluxBound Majorana Wick Coupled Patch Matter
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L] {g : Gauge L}

theorem singular_unit {U : Op d} (hu : U ∈ unitary (Op d)) (X : Op d) :
    sumSingular (dress U X) = sumSingular X := by
  apply mul_left_cancel₀ Real.pi_pos.ne'
  rw [← (freq_integral _).2,← (freq_integral _).2]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t _
  rw [freq,freq,pen_dress hu,unitary_ld hu]

theorem floor_link (T : Op d) : floorEnergy (Matter.link T) = -sumSingular T := by
  rw [floorEnergy,link_root,block_trace,magnitude_trace,magnitude_trace,singular_star]
  ring

def seams (g : Gauge L) := diagonal (phaseFix g)

omit [NeZero L] in
theorem seams_star (hp : periodic g) : star (seams g) = seams g := by
  rw [seams,star_eq_conjTranspose,diagonal_conjTranspose]
  congr 1; funext k; exact phase_star hp k

theorem seams_unit (hp : periodic g) : seams g ∈ unitary (Op (Cell L)) := by
  have hh : seams g * seams g = 1 := by
    simp [seams,diagonal_mul_diagonal,phase_sq hp]
  exact ⟨by rw [seams_star hp,hh],by rw [seams_star hp,hh]⟩

theorem seams_entry (hp : periodic g) (T : Op (Cell L)) (p q : Cell L) :
    dress (seams g) T p q = phaseFix g p * phaseFix g q * T p q := by
  rw [dress,seams_star hp,seams,mul_diagonal,diagonal_mul]; ring

theorem seams_step (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (b : Bool) :
    dress (seams g) (Matter.translate (step b) 1) = shift L b g := by
  ext p q
  rw [seams_entry hp,Matter.translate,one_smul,shift_entry,shift,shift_entry]
  split
  · subst q; rw [phase_next hl hg hp,show sg false = 1 from rfl,mul_one]
  simp

theorem seams_hop (hl : Even L) (hg : nflux g = 0) (hp : periodic g) :
    dress (seams g) (hop L) = 1 + shift L false g + shift L true g := by
  rw [hop_eq,dress_add,dress_add,dress_one (seams_unit hp)]
  rw [← seams_step hl hg hp false,← seams_step hl hg hp true]
  rfl

theorem matrix_hop (hl : Even L) (hg : nflux g = 0) (hp : periodic g) :
    matrix g 1 1 0 = Matter.link (dress (seams g) (hop L)) := by
  rw [matrix,generator,zero_smul,add_zero,kinetic_link,one_smul,one_smul,seams_hop hl hg hp]

theorem periodic_energy (hl : Even L) (hg : nflux g = 0) (hp : periodic g) :
    loopEnergy g 1 1 0 = -sumSingular (hop L) := by
  rw [loopEnergy,matrix_hop hl hg hp,floor_link,singular_unit (seams_unit hp)]

end Defect
end Kitaev
