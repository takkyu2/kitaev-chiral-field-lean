module

public import Chiral.GreenEntry

/-!
# A uniform cost for reversing one edge of the periodic isotropic lattice
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid FluxBound
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]

open Real

theorem reflected_freq {w : ℝ} (hw : 0 < w) (i : Cell L) (a : Axis) :
    freq (reflectAt (hop L) i (i+offset L a)) w - freq (hop L) w =
      log (pencilRatio (w^2) (localU L (w^2))) := by
  have hx := pow_pos hw 2
  have hp := ratio_pos hx (localU_nn L hx)
  have hn := norm_ne_zero_iff.mpr (pen_pd hx (hop L)).det_pos.ne'
  rw [freq,freq,sub_sub_sub_cancel_right,ld,ld,reflected_det hx,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,log_mul hn hp.ne']
  ring

theorem one_flip (hL : 29 ≤ L) (i : Cell L) (a : Axis) :
    21904/100000 ≤ sumSingular (hop L) - sumSingular (reflectAt (hop L) i (i+offset L a)) :=
  singular_gain hL _ _ (fun _ hw => reflected_freq hw i a)

end Defect
end Kitaev
