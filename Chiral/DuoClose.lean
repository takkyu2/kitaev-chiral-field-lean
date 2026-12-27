module

public import Chiral.DuoProduct

/-!
# Uniform approximation at large volumes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}

theorem approximate (ha : Bounded A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : Items d, Matches B ∧
      ∀ᶠ n in atTop, ∀ z, ‖A n z - B n z‖ ≤ ε) : Matches A := by
  refine ⟨ha,?_⟩
  intro F hf
  obtain ⟨c,hc,hb⟩ := hf.1
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(4*(c+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : c * δ ≤ ε/4 := by
    have hh : 4*(c+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
    nlinarith only [hh,hd]
  obtain ⟨B,hB,hv⟩ := h δ hd
  filter_upwards [hv,Metric.tendsto_nhds.mp (hB.test hf) _ (half_pos he)] with n hn hv
  rw [dist_zero_right] at hv ⊢
  have hh (z) : ‖F n z (A n z) - F n z (B n z)‖ ≤ ε/4 := by
    rw [← map_sub]
    exact (hb _ _ _).trans ((mul_le_mul_of_nonneg_left (hn z) hc).trans hd')
  refine (norm_le_norm_sub_add _ (deltaTest F B n)).trans_lt ?_
  have he' : deltaTest F A n - deltaTest F B n =
      (F n false (A n false) - F n false (B n false)) -
      (F n true (A n true) - F n true (B n true)) := by unfold deltaTest; abel
  rw [he']
  apply (add_le_add_left ((norm_sub_le _ _).trans (add_le_add (hh false) (hh true))) _).trans_lt
  linarith

theorem Matches.congr (hb : Matches B) (ha : Bounded A)
    (h : ∀ᶠ n in atTop, ∀ z, A n z = B n z) : Matches A := by
  apply approximate ha
  intro ε he
  refine ⟨B,hb,?_⟩
  filter_upwards [h] with n hn z
  simp [hn z,he.le]

theorem Matches.real {u : ℕ → ℝ} (ha : Matches A) (hu : ∀ n, |u n| ≤ b) :
    Matches (fun n z => u n • A n z) := by
  simp only [← Complex.coe_smul]
  exact ha.times (q := fun n => (u n:ℂ)) (u := b) fun n => by simpa using hu n

theorem Matches.rsmul (ha : Matches A) (b : ℝ) : Matches (fun n z => b • A n z) :=
  ha.real (b := |b|) fun _ => le_rfl

end SpinLimit
end Kitaev
