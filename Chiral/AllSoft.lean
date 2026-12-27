module

public import Chiral.SoftSectors

/-!
# One local spin approximation for all low energy columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

theorem soft_assembly (hL : 2^246 ≤ L) (hl : Even L)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (hκ : |κ| ≤ Patch.maxMass 80) (ht : 0 < t)
    (hu : u < refEnergy L x y κ + 1/400000) (hU : u ≤ Paths.low L x y κ + 4*t)
    (d : Chart (exactH L x y κ))
    (hX : Local (p,false) s X) (hs : l < L/2) (hnc : MaskCost n c)
    (hm : 60 ≤ m) (hj : n ≤ m) (hw' : m ≤ w) (hr : s+m*(4*(2*w)) ≤ r) (hlr : r+2*w+1 ≤ l)
    (hY : Local (p,false) l Y) (he : ‖compressAt k Y - centered k p P (hardAt k x y κ t) X‖ ≤ b) :
    ‖under d u * (Y + mean P X • (1:Obs L) - X) * under d u‖ ≤
      b + awayCost p s r m n (spent c t n w) * ‖X‖ := by
  have h₂ : 2 ≤ L := by omega
  have hz : 0 ≤ b := (norm_nonneg _).trans he
  have hc := hnc.pos
  have hu' : s ≤ l := by omega
  have hw : Local (p,false) l (Y + mean P X • (1:Obs L) - X) :=
    (hY.add (fun i _ j => (Commute.one_left _).smul_left _)).sub
      (fun i hi => hX i (hu'.trans_lt hi))
  have hf : ∀ g, lowPart d u g ≠ 0 → nflux g = 0 := fun _ h => part_flat hL hx hy hκ hu h
  apply all_parts h₂ hl hw hs hf (by unfold awayCost cropCost waveCost spent; positivity)
  intro g hN
  have hs' : sector g ≠ 0 := by
    intro hh
    exact hN (by rw [lowPart,hh,zero_mul])
  have hg := hf _ hN
  obtain ⟨T,hT,hgk⟩ := to_live h₂ hl hs (clear_flat hg _ _) hs' (hp.live hn)
  have ht' := hU.trans (add_le_add_left (flat_interval (by omega) hg hx hy hk hκ).1 _)
  have hv := away_low h₂ hl hp hn hx hy (hκ.trans (Patch.maxMass_le _)) ht ht' d hT hgk
    hX (by omega) hnc hm hj hw' hr hlr
  exact away_shift hT hgk hX hu' hY (part_in _ _ _) (part_proj h₂ _ _ _).isSelfAdjoint
    (Swap.proj_norm (part_proj h₂ _ _ _)) P _ hv he

theorem centered_herm (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hh : star X = X) (p : Cell L) (G : Op (Pin L)) :
    star (centered k p P G X) = centered k p P G X := by
  have he : star (mean P X) = mean P X := by
    rw [mean,← trace_conjTranspose,← star_eq_conjTranspose,star_mul,hh,
      hp.proj.isSelfAdjoint.star_eq,trace_mul_comm]
  rw [centered,star_sub,process_herm hL hl hp hn hh,star_smul,he,
    (sector_proj _).isSelfAdjoint.star_eq]

theorem sector_present (hp : Slice k x y κ P) (hn : P ≠ 0) : sector k ≠ 0 := by
  intro hh
  apply hn
  rw [← hp.support,hh,zero_mul]

theorem slice_choice (hL : 2^246 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hκ : |κ| ≤ Patch.maxMass 80) :
    ∃ k : Gauge L, ∃ P, Slice k x y κ P ∧ P ≠ 0 := by
  choose P hP using sector_slice hL hl hx hy hk hκ
  obtain ⟨k,hk⟩ := slice_exists hP (by omega) hl
  exact ⟨k,P k,hP k,hk⟩

end Soft
end Kitaev
