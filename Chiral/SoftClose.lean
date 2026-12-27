module

public import Chiral.OrbitSizes
public import Chiral.CloseInterval
public import Chiral.CroppedCentral

/-!
# Exact matching on a spin energy interval by a localized correction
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

open Scale

theorem star_mean (hp : Slice k x y κ P) (hh : star X = X) : star (mean P X) = mean P X := by
  rw [mean,← trace_conjTranspose,← star_eq_conjTranspose,star_mul,hh,
    hp.proj.isSelfAdjoint.star_eq,trace_mul_comm]

structure SpinWindow (L : ℕ) [NeZero L] (x y κ t u : ℝ) : Prop where
  size : 2^246 ≤ L
  even : Even L
  x_near : Near x
  y_near : Near y
  nz : κ ≠ 0
  mass : |κ| ≤ Patch.maxMass 80
  positive : 0 < t
  clean : u < refEnergy L x y κ + 1/400000
  edge : u ≤ Paths.low L x y κ + 4*t

theorem soft_close (h : SpinWindow L x y κ t u) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (d : Chart (exactH L x y κ))
    (hX : Local (p,false) s X) (hh : star X = X) (hr : 2*r < L/2) (hnc : MaskCost n c)
    (hs : Sizes s r m w n l) (ha : ‖centered k p P (hardAt k x y κ t) X‖ ≤ a)
    (hb : price c t r m w n * ‖X‖ ≤ a) :
    ∃ Y, star Y = Y ∧ Matches (under d u) X Y (mean P X) ∧ Envelope p l Y (sumCost l*a) (2*r) := by
  have h₂ : 2 ≤ L := by have := h.size; omega
  have hl := h.even
  have ht := h.positive
  have hx := h.x_near
  have hy := h.y_near
  have hκ := h.mass
  have hs' : s < L/2 := by have := hs.inner; omega
  obtain ⟨j,hj,hj'⟩ := last_radius (show 1 ≤ r by have := hs.edge; omega) hr hl
  let A (i : ℕ) := centered k p P (crop p (reach r i) (Shell.high k x y κ t)) X
  have hg (i : ℕ) : Admissible p (legRadius r i) k (A i) := by
    refine ⟨centered_herm h₂ hl hp hn hh _ _,centered_sector h₂ hl hp hn hs' hX _,
      stable_centered h₂ hl hp hn hX ?_ le_rfl (((hs.spread i).path hnc h₂ hx hy hκ ht p k).herm)⟩
    change s ≤ 2 * reach r i
    have := (hs.spread i).inner
    omega
  have hb' (i : ℕ) : ‖A i - centered k p P (hardAt k x y κ t) X‖ ≤ a*fade l i := by
    have hi := hs.spread i
    exact (cropped h₂ hl hp hn hX hs' (hi.path hnc h₂ hx hy hκ ht p k)
      hi.stage hi.loops hi.high).trans (crop_fade hnc.pos ht p i hs.power hi.inner hb)
  obtain ⟨Y,hY,hH,he,hE⟩ := stitch (sector_present hp hn) ha A (j := j)
    (fun i _ => hg i) (fun i _ => hb' i)
  have hjm := hs.spread j
  have hv := soft_assembly h.size hl hp hn hx hy h.nz hκ ht h.clean h.edge d hX hj hnc
    hjm.loops hjm.high hjm.width hjm.stage hjm.room hY (he.symm ▸ hb' j :
      ‖compressAt k Y - centered k p P (hardAt k x y κ t) X‖ ≤ a*fade l j)
  refine ⟨_,close_herm (under_proj _ _) hh hH (star_mean hp hh),close_matches (under_proj d u) _ _ _,
    close_envelope ((norm_nonneg _).trans ha) hj' hE ?_⟩
  exact hv.trans ((add_le_add le_rfl (away_fade hnc.pos ht p j hs.power hjm.inner hb)).trans_eq
    (by ring))

end Soft
end Kitaev
