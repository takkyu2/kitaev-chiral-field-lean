module

public import Chiral.TimeKernel

/-!
# Exact smooth filters, uniform norm bounds
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open MeasureTheory FourierTransform Real
open scoped SchwartzMap FourierTransform

variable {d : Type} [Fintype d] [DecidableEq d] {A X Y : Op d} {B : Frame d} {s t g : ℝ}

theorem time0 (ha : A.IsHermitian) (V : Op d) (u : ℝ) :
    ‖evolve A u V‖ ≤ ‖V‖ * |u|^0 := by simp [evolve_norm ha]

theorem time1 (ha : A.IsHermitian) (V : Op d) (u : ℝ) :
    ‖timeAnti A V u‖ ≤ ‖V‖ * |u|^1 := by rw [pow_one]; exact timeAnti_le ha _ _

theorem channel_time (ha : A.IsHermitian) (hb : Diagonalizes A B) (hg : 0 < g) (V : Op d) :
    channel A B g V = ∫ u, windowed g (fun z => evolve A z V) u := by
  apply by_blocks B
  intro i j
  have hx := block_r ha hb i
  have hy := block_l hb j
  rw [channel,sandwich ha hb hx hy,window_block hg (evolve_cont A V) (time0 ha V)
    _ _ _ (evolve_block hx hy V),low_time,Complex.coe_smul]

theorem generator_time (ha : A.IsHermitian) (hb : Diagonalizes A B) (hg : 0 < g) (V : Op d) :
    generator A B g V = ∫ u, windowed g (timeAnti A V) u := by
  apply by_blocks B
  intro i j
  have hx := block_r ha hb i
  have hy := block_l hb j
  rw [generator,sandwich ha hb hx hy,window_block hg (timeAnti_cont A V) (time1 ha V)
    _ _ _ (timeAnti_block hx hy V),weight_time,Complex.coe_smul]

theorem channel_le (ha : A.IsHermitian) (hb : Diagonalizes A B) (hg : 0 < g) (V : Op d) :
    ‖channel A B g V‖ ≤ moment 0 * ‖V‖ := by
  rw [channel_time ha hb hg]
  simpa only [pow_zero,mul_one] using window_norm hg (time0 ha V)

theorem generator_le (ha : A.IsHermitian) (hb : Diagonalizes A B) (hg : 0 < g) (V : Op d) :
    ‖generator A B g V‖ ≤ (2*π * moment 1) * ‖V‖ / g := by
  rw [generator_time ha hb hg]
  apply (window_norm hg (time1 ha V)).trans_eq
  rw [timeScale,pow_one]
  ring

end Frequency
end Kitaev
