module

public import Chiral.SectorEnergy

/-!
# A vacuum and a uniform lower estimate for each spin-loop sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Bloch Patch
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ} {P : Obs L}

structure Slice (g : Gauge L) (x y κ : ℝ) (P : Obs L) : Prop where
  proj : IsStarProjection P
  support : sector g * P = P
  active : ¬(nflux g = 0 ∧ ¬periodic g) → P = 0
  counts : P ≠ 0 → TwoGap P (clamp (sector g) (countAt g x y κ))
  dim : trace P = if nflux g = 0 ∧ ¬periodic g then trace (code L * sector g) else 0
  action : exactH L x y κ * P = loopEnergy g x y κ • P
  upper : exactH L x y κ * P ≤ high L x y κ • P
  lower : low L x y κ • sector g + bulkGap x y κ • (sector g-P) ≤ exactH L x y κ * sector g

theorem Slice.right (h : Slice g x y κ P) : P * sector g = P := by
  have he := congrArg star h.support
  rwa [star_mul,show star P = P from h.proj.isSelfAdjoint,
    show star (sector g) = sector g from (sector_proj _).isSelfAdjoint] at he

theorem Slice.flat (h : Slice g x y κ P) (hL : 2 ≤ L) : Kitaev.flat L * P = P := by
  by_cases hg : nflux g = 0
  · rw [← h.support,← mul_assoc,flat_sector hL hg]
  rw [h.active fun ht => hg ht.1,mul_zero]

theorem Slice.empty (hn : ¬(nflux g = 0 ∧ ¬periodic g))
    (hh : (low L x y κ + bulkGap x y κ) • sector g ≤ exactH L x y κ * sector g) :
    Slice g x y κ 0 := by
  refine ⟨⟨by change _ * _ = _; simp,by change star _ = _; simp⟩,mul_zero _,fun _ => rfl,
    fun h => (h rfl).elim,by simp [hn],by simp,by simp,?_⟩
  rwa [sub_zero,← add_smul]

theorem sector_slice (hL : 2^246 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ maxMass 80) (g : Gauge L) :
    ∃ P, Slice g x y κ P := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have ht : 32 ≤ L := le_trans (by norm_num : 32 ≤ (2:ℕ)^246) hL
  have hz := sector_proj g
  by_cases hg : nflux g = 0
  · have he := flat_interval ht hg hx hy hk hm
    have hc := sector_excess hs hl hg hx hy hk
    have hd {P : Obs L} (hp : sector g - P ≤ countAt g x y κ * sector g) :
        low L x y κ • sector g + bulkGap x y κ • (sector g - P) ≤
          exactH L x y κ * sector g := by
      have h₁ := smul_le_smul_of_nonneg_right he.1 hz.nonneg
      have h₂ := (smul_le_smul_of_nonneg_left hp (gap_positive hx hy hk).le).trans hc
      exact (add_le_add h₁ le_rfl).trans (le_sub_iff_add_le'.mp h₂)
    by_cases hper : periodic g
    · refine ⟨0,Slice.empty (by simp [hper]) ?_⟩
      have hv := hd (P := 0) (by rw [sub_zero]; exact periodic_gap hs hl hg hper hx hy hk)
      rwa [sub_zero,← add_smul] at hv
    obtain ⟨P,hP,hr⟩ := nonperiodic_gap hs hl hg hper hx hy hk
    have hco : Commute (countAt g x y κ) (sector g) := form_sector _ _
    obtain ⟨hsu,hri,hki⟩ := clamp_support hz hco hP
    have hu := vacuum_exact hs hl hg hx hy hk hsu hki
    refine ⟨P,hP.proj,hsu,fun h => (h ⟨hg,hper⟩).elim,fun _ => hP,?_,hu,?_,hd ?_⟩
    · have hv := (code_proj _).mul hz (code_comm_sector hs _)
      rw [ite_eq_left ⟨hg,hper⟩,trace_projector hP.proj.isSelfAdjoint hP.proj.isIdempotentElem.eq,
        trace_projector hv.isSelfAdjoint hv.isIdempotentElem.eq,hr]
    · rw [hu]
      exact smul_le_smul_of_nonneg_right he.2 hP.proj.nonneg
    have hv := restrict_bound hz hco hP
    have hpos : 0 ≤ sector g-P := by
      have hcomm : Commute (sector g) P := hsu.trans hri.symm
      have h := (hz.mul hP.proj.one_sub ((Commute.one_right _).sub_right hcomm)).nonneg
      rwa [mul_sub,mul_one,hsu] at h
    rw [two_smul] at hv
    exact (le_add_of_nonneg_right hpos).trans hv
  exact ⟨0,Slice.empty (fun h => hg h.1)
    ((smul_le_smul_of_nonneg_right (flux_interval hL hg hx hy hm) hz.nonneg).trans
      (sector_lower hs g x y κ))⟩

end Paths
end Kitaev
