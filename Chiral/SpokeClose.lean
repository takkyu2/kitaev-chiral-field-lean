module

public import Chiral.SpokeControl
public import Chiral.ColumnDistance

/-!
# Perturbation bounds for certified primal and dual residuals
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {E G : Axis → Op d} {a : Axis} {z w F j k V W : Op d}
variable {u v r : ℝ}

theorem near_sub {U V : Op d} (h : Close R X Y u) (h' : Close R U V v) :
    Close R (X-U) (Y-V) (u+v) := by
  have hv := h.add (h'.real (-1))
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using hv

theorem near_right (hr : State R) (hc : Close R X Y u) (hz : ‖z‖ ≤ v) :
    |gram R 1 z X - gram R 1 z Y| ≤ v*u := by
  obtain ⟨K,hk,he⟩ := hc
  rw [← gram_sub',gr_right he]
  exact gr_norm hr hz hk

theorem near_left (hr : State R) (hc : Close R X Y u) (hz : ‖z‖ ≤ v) :
    |gram R 1 X z - gram R 1 Y z| ≤ v*u := by
  rw [gram_symm hr (star_one _) X,gram_symm hr (star_one _) Y]
  exact near_right hr hc hz

theorem near_self (hr : State R) (hc : Close R X Y u) (hv : 0 ≤ v)
    (hy : gram R 1 Y Y ≤ v^2) (he : u+v ≤ r) : gram R 1 X X ≤ r^2 := by
  obtain ⟨K,hk,h⟩ := hc
  have hu := (norm_nonneg K).trans hk
  have hx : gram R 1 (X-Y) (X-Y) ≤ u^2 := by
    rw [gr_both hr (star_one _) h]
    exact gram_unit_bound hr hk
  have hh := gram_triangle hr zero_le_one hu hv hx hy
  rw [sub_add_cancel] at hh
  exact hh.trans (pow_le_pow_left₀ (add_nonneg hu hv) he _)

theorem near_value (hr : State R) {F' V' W' : Op d}
    (hf : Close R F F' (2/10^6)) (hv : Close R V V' (1/10^6))
    (hw : Close R W W' (2/10^7)) (hz : ‖z‖ ≤ 30) (hj : ‖j‖ ≤ 430) (hk : ‖k‖ ≤ 2100)
    (ht : testValue R z F' V' W' j k ∈ Set.Icc (611969/1000) (611970/1000)) :
    testValue R z F V W j k ∈ Set.Icc (611966/1000) (611973/1000) := by
  have h₀ := abs_le.mp (near_right hr hf hz)
  have h₁ := abs_le.mp (near_left hr hv hj)
  have h₂ := abs_le.mp (near_left hr hw hk)
  unfold testValue at ht ⊢
  constructor <;> linarith only [h₀,h₁,h₂,ht.1,ht.2]

end Defect.Spokes
end Kitaev
