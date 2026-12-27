module

public import Chiral.Cover

/-!
# Local emptiness in each physical spin sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {g : Gauge L} {r s : ℕ}
variable {A B : Op (Pin L)} {P Q : Obs L}

/-- The only monitored excitations are the frustrated faces inside the
window and occupations in the chosen one-particle subspace. -/
structure SliceTest (g : Gauge L) (p : Cell L) (r : ℕ) (A : Op (Pin L)) (P : Obs L) : Prop where
  proj : IsStarProjection P
  right : P * sector g = P
  clean : ¬clear p r g → P = 0
  kill : form leg A * P = 0
  bound : sector g - P ≤ flaw p r g • sector g + form leg A * sector g

theorem SliceTest.left (h : SliceTest g p r A P) : sector g * P = P := by
  have he := congrArg star h.right
  rwa [star_mul,h.proj.isSelfAdjoint.star_eq,(sector_proj _).isSelfAdjoint.star_eq] at he

theorem slice_test (ha : 0 ≤ A) (hh : ∃ R, Empty R (form leg A)) (g : Gauge L)
    (p : Cell L) (r : ℕ) : ∃ P, SliceTest g p r A P := by
  have hz := sector_proj g
  obtain ⟨R,hr⟩ := hh
  have hc := hr.comm hz.isSelfAdjoint (form_sector g _)
  by_cases h : clear p r g
  · refine ⟨R*sector g,hr.proj.mul hz hc,by rw [mul_assoc,hz.isIdempotentElem.eq],
      fun hn => (hn h).elim,by rw [← mul_assoc,hr.kill,zero_mul],?_⟩
    have he := compress_mono hr.gap (sector_herm g)
    rw [mul_sub,sub_mul,mul_one,hz.isIdempotentElem.eq,restrict_eq hz hc,
      restrict_eq hz (form_sector _ _)] at he
    exact he.trans (le_add_of_nonneg_left (smul_nonneg (flaw_pos _ _ _) hz.nonneg))
  refine ⟨0,start_empty,zero_mul _,fun _ => rfl,mul_zero _,?_⟩
  have he := smul_le_smul_of_nonneg_right (dirty h) hz.nonneg
  have hu := compress_mono (form_nonneg leg ha) (sector_herm g)
  rw [mul_zero,zero_mul,restrict_eq hz (form_sector _ _)] at hu
  rw [sub_zero]
  rw [one_smul] at he
  exact he.trans (le_add_of_nonneg_right hu)

theorem SliceTest.maximal (h : SliceTest g p r A P)
    (hc : clear p r g) (hz : sector g * Q = Q) (hk : form leg A * Q = 0) : P * Q = Q := by
  have hf : flaw p r g = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    unfold near
    split
    next hh => rw [hc q hh,mul_zero]
    rw [zero_mul]
  have hu : 0 ≤ sector g - P := by
    have he := compress_mono (proj_le h.proj) (sector_herm g)
    rw [h.left,h.right,mul_one,(sector_proj g).isIdempotentElem.eq] at he
    exact sub_nonneg.mpr he
  have he := annihilate hu h.bound (Z := Q)
    (by rw [hf,zero_smul,zero_add,mul_assoc,hz,hk])
  rwa [sub_mul,hz,sub_eq_zero,eq_comm] at he

theorem SliceTest.larger (h : SliceTest g p r A P) (k : SliceTest g p s B Q)
    (hs : r ≤ s) (ha : 0 ≤ A) (hb : A ≤ B) : P*Q = Q := by
  by_cases hc : clear p s g
  · exact h.maximal (clear_le hc hs) k.left
      (annihilate (form_nonneg _ ha) (form_mono _ hb) k.kill)
  rw [k.clean hc,mul_zero]

theorem SliceTest.other {g' : Gauge L} (h : SliceTest g p r A P) (k : SliceTest g' p s B Q)
    (hne : g ≠ g') : P*Q = 0 := by
  rw [← h.right,← k.left,← mul_assoc,mul_assoc P (sector g),
    show sector g * sector g' = 0 from (loop_checks L).joint_orthogonal hne,mul_zero,zero_mul]

end Shell
end Kitaev
