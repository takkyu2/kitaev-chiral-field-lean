module

public import Chiral.SegmentReady
public import Chiral.PlanWindow
public import Chiral.GapLimit
public import Chiral.LocalBand

/-!
# A volume-dependent mesh tolerance for a volume-independent relative bound
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft Paths Majorana FluxBound Matter Bloch
open scoped MatrixOrder

variable {N n l j k : ℕ} {a b c x y κ : ℝ} {P : Plan}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H D : Obs L} {V X Y : Cell L → Obs L}
variable {d : Chart (exactH L x y κ)}

open Thermal FinalStep Filter
variable {g v u w : ℝ} {F : Frame (Space L)}

def meshTol (L : ℕ) := 1 / (L:ℝ)^7

theorem mesh_pos (L : ℕ) [NeZero L] : 0 < meshTol L := by
  have := NeZero.pos L
  unfold meshTol; positivity

theorem mesh_budget (_ha : 0 ≤ a) (hc : 0 < c) (_hv : 1 ≤ v) :
    ∀ᶠ L : ℕ in atTop, 24*meshTol L*(L:ℝ)^6 ≤ 1 ∧
      (L:ℝ)^2*(12*meshTol L*a) ≤ c ∧
      v^12 ≤ meshTol L*(((L/8:ℕ):ℝ)+1)^12 := by
  filter_upwards [large_nat 24,large_nat (12*a/c),large_nat (8^12*v^12)] with L h hl hh
  have hL : 1 ≤ (L:ℝ) := by linarith
  have hp : 0 < (L:ℝ) := by linarith
  have h5 : (L:ℝ) ≤ (L:ℝ)^5 := le_self_pow₀ hL (by decide)
  unfold meshTol
  refine ⟨?_,?_,?_⟩
  · field_simp
    exact h
  · have hu := (div_le_iff₀ hc).mp (hl.trans h5)
    field_simp
    linarith only [hu]
  have hs : (L:ℝ) ≤ 8*(((L/8:ℕ):ℝ)+1) := by
    exact_mod_cast (show L ≤ 8*(L/8+1) by omega)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : 0 < (8:ℝ)^12)
  calc
    _ = (8^12*v^12)*(L:ℝ)^7 := by ring
    _ ≤ (L:ℝ)^5*(L:ℝ)^7 := by gcongr; exact hh.trans h5
    _ = (L:ℝ)^12 := by ring
    _ ≤ (8*(((L/8:ℕ):ℝ)+1))^12 := by gcongr
    _ = _ := mul_pow _ _ _

theorem mesh_local {K : Triple} (h : explicitRegime K κ) :
    ∀ᶠ L : ℕ in atTop, spinLocal K κ L ≤ meshTol L := by
  have hc := (size_rate h).1
  have ht := ((Real.summable_pow_mul_exp_neg_nat_mul 7
    (show 0 < spinRate K κ/2 by positivity)).mul_left (prefactor (spinRate K κ))).tendsto_atTop_zero
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),large_nat 1] with L hl hL
  have hp : 0 < (L:ℝ) := by linarith
  unfold meshTol spinLocal
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ hl.le
  exact le_of_eq (by ring_nf)

end Schedule
end Kitaev
