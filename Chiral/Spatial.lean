module

public import Chiral.SitePath

/-!
# Turning on the interior and exterior of a torus separately
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ} {C : Obs L → Prop}

variable {T : SitePath L}

theorem inward (hL : 64 ≤ L) (i : Site L) (h : Regular T a) (hg : SlowGap T g) :
    Route (fun t => put T (rise (ramp i (L/32)) t)) (outsideTest i (L/32)) (L/32) a (pace a) g := by
  have hs := slow_ramp i hL
  apply h.route hg (fun _ => hs.rise)
  intro t u _ htu _ p
  constructor
  · rw [rise,rise,← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr htu),abs_of_nonneg (hs.1 p).1]
    exact mul_le_of_le_one_right (sub_nonneg.mpr htu) (hs.1 p).2
  by_cases hd : rad i.1 p ≤ 3*(L/32)
  · exact Or.inr (safe_near hd)
  have hz : height i (L/32) p = 0 := by unfold height; omega
  exact Or.inl (by simp [rise,ramp,hz])

theorem outward (hL : 64 ≤ L) (i : Site L) (h : Regular T a) (hg : SlowGap T g) :
    Route (fun t => put T (finish (ramp i (L/32)) t)) (Local i (L/32)) (L/32) a (pace a) g := by
  have hs := slow_ramp i hL
  apply h.route hg (fun _ => hs.finish)
  intro t u _ htu _ p
  constructor
  · rw [finish,finish,add_sub_add_left_eq_sub,← sub_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr htu),abs_of_nonneg (sub_nonneg.mpr (hs.1 p).2)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr htu) (sub_le_self _ (hs.1 p).1)
  by_cases hd : 2*(L/32) < rad i.1 p
  · exact Or.inr (safe_far hd)
  have hz : height i (L/32) p = L/32 := by unfold height; omega
  have hp : ((L/32:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show L/32 ≠ 0 by omega)
  exact Or.inl (by simp [finish,ramp,hz,hp])

end Thermal
end Kitaev
