module

public import Chiral.MetricEntries
public import Chiral.MetricCompare

/-!
# Three physical Gram bounds and the trial vacuum component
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

namespace Col

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

variable {T R P A : Op d} {D : Ladder d} {E G : Axis → Op d} {a : Axis}

theorem vacuum_T (ht : T * R = 0) (hr : State R) (hs : star T = T) (X : Op d) :
    gram R T 1 X = 0 := by
  rw [gram_symm hr hs,gr_action ht,action_one]
  simp [Wick.gram,mean]

variable [Nonempty d]

theorem model_error (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) (ht : T * R = 0)
    (hx : ready x = true) (hy : ready y = true) :
    |gram R (metric T E) (ket D x) (ket D y) - model R D x y| ≤ 1/20000 := by
  have h₁ := reflected_error h hl hf hd hr ht hx hy
  have h₂ : |gram R T (ket D x) (ket D y) - gram R 1 (ket D x) (toe D y)| ≤
      28 * (168/10^9) := by
    rw [gr_action ht,← gram_sub']
    exact gr_norm hr (initial_norm hf hx) (initial_evolve hf hy)
  rw [reflected h,model,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem vac_error (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) (ht : T * R = 0)
    (hy : ready y = true) :
    |gram R (metric T E) 1 (ket D y) - modelVac R D y| ≤ 1/20000 := by
  have h₁ := reflected_error h hl hf hd hr ht vac_ready hy
  rw [ket_vac] at h₁
  rw [reflected h,vacuum_T ht hr h.tstar,modelVac,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2]

theorem B_bound (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9)
    (hr : State R) (ht : T*R = 0) (hp : P*R = R) :
    gram R (metric T E) (trial D P zTrial) (trial D P zTrial) ≤ 446001/1000 := by
  have hb : star (metric T E) = metric T E := (zero_le_one.trans h.metric_lower).isSelfAdjoint
  have hh := model_error h hl hf hd hr ht z_ready z_ready
  rw [gr_both hr hb (trial_R hp D zTrial)]
  linarith only [(abs_le.mp hh).2,model_B hr hf]

theorem O_bound (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9)
    (hr : State R) (ht : T*R = 0) (hp : P*R = R) :
    29564/1000 ≤ gram R (metric T E) 1 (trial D P zTrial) := by
  have hh := vac_error h hl hf hd hr ht z_ready
  rw [gr_right (trial_R hp D zTrial)]
  linarith only [(abs_le.mp hh).1,model_O hr hf]

theorem D_bound (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) (ht : T*R = 0) :
    Wick.scalar R (metric T E) ≤ 25748/10000 := by
  have hh := vac_error h hl hf hd hr ht vac_ready
  rw [ket_vac,show gram R (metric T E) 1 1 = Wick.scalar R (metric T E)
    by simp [Wick.gram,Wick.scalar]] at hh
  linarith only [(abs_le.mp hh).2,model_D hr hf]

omit [Nonempty d] in
theorem Z_bound (hr : State R) (hf : Frame T R P D) (hp : P*R = R) :
    |Wick.scalar R (trial D P zTrial)| ≤ 12 := by
  rw [show Wick.scalar R (trial D P zTrial) = gram R 1 1 (trial D P zTrial)
    by simp [Wick.gram,Wick.scalar],gr_right (trial_R hp D zTrial)]
  exact head_bound hr hf

end Col

end Bath

end Defect
end Kitaev
