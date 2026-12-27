module

public import Chiral.SpatialBound

/-!
# Stop each cell at its own prescribed time
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real Paths Propagation
open scoped MatrixOrder

variable {a b c d s t u v g : ℝ} {L : ℕ} [NeZero L]
variable {i j : Site L} {R V : Obs L} {D F : Frame (Space L)}
variable {T : SitePath L} {f w : Cell L → ℝ}
variable {p : Cell L}

/-- The pointwise minimum preserves the original spatial modulus. -/
theorem min_dist : |min a b - min c d| ≤ max |a-c| |b-d| := by
  have ha := abs_le.mp (le_max_left |a-c| |b-d|)
  have hb := abs_le.mp (le_max_right |a-c| |b-d|)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith only [ha.1,min_le_left c d])
      (by linarith only [hb.1,min_le_right c d])
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  exact le_min (by linarith only [ha.2,min_le_left a b])
    (by linarith only [hb.2,min_le_right a b])

omit [NeZero L] in
theorem Slow.cap (hf : Slow f) (hw : Slow w) :
    Slow (fun p => min (f p) (w p)) := by
  refine ⟨fun p => ⟨le_min (hf.1 p).1 (hw.1 p).1,
    (min_le_left _ _).trans (hf.1 p).2⟩,?_⟩
  intro p q
  apply (mul_le_mul_of_nonneg_left min_dist (Nat.cast_nonneg L)).trans
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg L)]
  exact max_le (hf.2 p q) (hw.2 p q)

/-- Travel along T, stopping at a possibly different value in each cell. -/
def capped (T : SitePath L) (f : Cell L → ℝ) : SitePath L :=
  fun p t => T p (min (f p) t)

omit [NeZero L] in
theorem Slow.inside (hf : Slow f) (p : Cell L) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    min (f p) t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (hf.1 p).1 ht.1,(min_le_left _ _).trans (hf.1 p).2⟩

theorem Regular.capped (h : Regular T a) (hf : Slow f) : Regular (capped T f) a := by
  refine ⟨fun p _ ht => h.herm _ _ (hf.inside p ht),
    fun p _ ht => h.atCell _ _ (hf.inside p ht),?_⟩
  intro p t u ht hu
  apply (h.lip p _ _ (hf.inside p ht) (hf.inside p hu)).trans
  exact mul_le_mul_of_nonneg_left (min_dist.trans
    (max_le (by rw [sub_self,abs_zero]; exact abs_nonneg _) le_rfl)) h.nonneg

theorem SlowGap.capped (h : SlowGap T g) (hf : Slow f) : SlowGap (capped T f) g :=
  fun _ hw => h _ (hf.cap hw)

theorem cap_zero (T : SitePath L) (hf : Slow f) : put (capped T f) 0 = put T 0 := by
  exact Finset.sum_congr rfl fun p _ => congrArg (T p) (min_eq_right (hf.1 p).1)

theorem cap_one (T : SitePath L) (hf : Slow f) : put (capped T f) 1 = put T f := by
  exact Finset.sum_congr rfl fun p _ => congrArg (T p) (min_eq_left (hf.1 p).2)

end Thermal
end Kitaev
