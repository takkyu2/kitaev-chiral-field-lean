module

public import Chiral.Residual

/-!
# An unconditional volume-independent upper bound for the cubic response
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Frequency
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B C X Y V W Z P : Op d}

open Coupled
variable {a b c : Axis} {R T H : Op d} {L G : Axis → Op d}

variable [Nonempty d]

omit [Nonempty d] in
theorem StarSystem.termR_norm (h : StarSystem P T A L G) (a : Axis) :
    ‖termR A G a‖ = ‖G a‖ := by
  have ht := norm_dress h.center.unit (G a)
  rwa [dress,h.astar] at ht

theorem StarSystem.injector_bound (h : StarSystem P T A L G) (hl : EdgeClifford L) (a : Axis) :
    ‖injector P A L a‖ ≤ 1 := by
  have hx : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary h.center.unit
  have hy : ‖L a‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Reflection.unit ⟨h.links _,hl.1 _⟩)
  have hv := (norm_mul_le P A).trans (mul_le_mul (Swap.proj_norm h.proj) hx.le
    (norm_nonneg A) zero_le_one)
  have ht := (norm_add_le (1:Op d) (L a)).trans (add_le_add norm_one.le hy.le)
  rw [injector,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hv ht (norm_nonneg _) (by norm_num))) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans
      (by norm_num)

theorem StarSystem.zero_trial (h : StarSystem P T A L G) (hr : State R) (hl : EdgeClifford L)
    (a : Axis) : Trial R P T A L a 0 0 1 1 := by
  simp only [Trial,residualW,residualZ,mul_zero,smul_zero,add_zero,sub_zero,true_and]
  exact ⟨gram_unit_bound hr (h.injector_bound hl a),gram_unit_bound hr (Swap.proj_norm h.proj)⟩

theorem StarSystem.value_bound (h : StarSystem P T A L G) (hr : State R) (hl : EdgeClifford L)
    (hb : ∀ a, ‖G a‖ ≤ 400000) : |2 * coefficient R A T L G| ≤ 10^25 := by
  have ht := h.certify (s := 1600001) (r := 640000400000) (u := 1280000800000) (v := 0)
    (t := 400000) (c₀ := 0) (ε := 0) (w := 1) (z := 1) hr hl zero_le_one zero_le_one
    (by norm_num) (by norm_num) le_rfl (fun a => (h.termR_norm a).trans_le (hb a))
    (fun _ => 0) (fun _ => 0) (h.zero_trial hr hl) (by norm_num) (by norm_num) (by norm_num)
    (by simp [gram,mean]) (by simp [angular,gram,mean,scalar])
  rw [sub_zero] at ht
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [ht]

end Wick
namespace Wick
open Paths Majorana Coupled Patch FluxBound Frequency
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Site L} {p : Cell L}

theorem spinValue_bound (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) {P : Obs L} (hP : VacuumBlock g 1 1 P)
    {f : Site L → ℝ} (hf : Silent i f) : |2 * spinValue g P f i| ≤ 10^25 := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  exact (physical_system hL hl hg hp hf).value_bound (average_state hP.1 hP.2.1)
    (link_clifford (rail_legs hp) hs i) (fun a =>
      (Swap.compress_norm (sector_proj g) _).trans (edgeRay_spec hL hl hg i a).2.2.2)

end Wick
end Kitaev
