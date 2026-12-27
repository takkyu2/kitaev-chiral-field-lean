module

public import Chiral.ShellSlice

/-!
# Every nonzero flat sector meets the dimer code
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {X : Obs L} {p : Cell L}

def except (p : Cell L) := (Finset.univ.erase p).toList

theorem except_mem (p q : Cell L) : q ∈ except p ↔ q ≠ p := by simp [except]

theorem put_back (p : Cell L) : (p :: except p).Perm (cells L) := by
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_cons.mpr ⟨by simp,Finset.nodup_toList _⟩)
    (Finset.nodup_toList _)).mpr
  intro q
  by_cases h : q = p <;> simp [h]

theorem last_check {Y : Cell L → Obs L} (hc : ∀ i j, Commute (Y i) (Y j))
    (hy : word (cells L) Y * X = X) (h : ∀ i, i ≠ p → Y i * X = X) : Y p * X = X := by
  rw [← word_perm (put_back p) (fun i _ j _ => hc i j),word_cons,mul_assoc,
    word_fixed (fun i hi => h i ((except_mem p i).mp hi))] at hy
  exact hy

theorem dimer_trace (g : Gauge L) (l : List (Cell L)) (hn : l.Nodup) (hz : (0:Cell L) ∉ l) :
    2^l.length * trace (vacuum l az * sector g) = trace (sector g) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    simp only [List.mem_cons,not_or] at hz
    have hp := stem_path i
    have hc : Commute (stem i) (vacuum l az) := by
      apply vacuum_commute
      intro j hj
      have h1 : (0:Cell L) ≠ j := fun h => hz.2 (h ▸ hj)
      have h2 : i ≠ j := fun h => hi (h ▸ hj)
      simpa [δ,h1,h2] using hp.dimer j
    have hu : Cross (stem i) (az i) 1 := by simpa [δ,hz.1] using hp.dimer i
    rw [List.length_cons,pow_succ,vacuum_cons,mul_assoc,mul_assoc,
      trace_half hp.unit hu (hc.mul_right (path_sector hp g))]
    exact ih hl hz.2

theorem live_flat (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hn : sector g ≠ 0) :
    Live g := by
  let V := vacuum (except 0) (az (L := L))
  have hv (i : Cell L) (hi : i ≠ 0) : az i * (V * sector g) = V * sector g := by
    rw [← mul_assoc,(dimer_checks L).fixed ((except_mem _ _).mpr hi)]
  have hc : Commute (parity L) V := by
    apply vacuum_commute
    exact fun i _ => (word_commute (l := cells L) (f := az) fun j _ => az_az i j).symm
  have hh : parity L * (V * sector g) = V * sector g := by
    rw [← mul_assoc,hc.eq,mul_assoc,parity_sector hL hl hg]
  have ha : aligned L * (V * sector g) = V * sector g := by
    apply vacuum_fixed
    intro i _
    by_cases hi : i = 0
    · subst i; exact last_check az_az hh hv
    exact hv i hi
  have hj : aligned L * sector g = V * sector g := by
    have ht : V * aligned L = aligned L := vacuum_fixed fun i _ => az_aligned i
    have he : Commute (aligned L) V := vacuum_commute fun i _ =>
      (vacuum_commute (l := cells L) (f := az) fun j _ => az_az i j).symm
    rw [← ha,← mul_assoc,he.eq,ht]
  intro hu
  rw [code_sector hL hg,hj] at hu
  have he := dimer_trace g (except 0) (Finset.nodup_toList _) (by simp [except])
  change _ * trace (V * sector g) = _ at he
  rw [hu,mul_zero] at he
  exact hn ((nonneg_iff_posSemidef.mp (sector_proj g).nonneg).trace_eq_zero_iff.mp he.symm)

end Shell
end Kitaev
