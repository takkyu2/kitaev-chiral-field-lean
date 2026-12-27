module

public import Chiral.AwayRows
public import Chiral.LowSector

/-!
# Every flat sector uses a single auxiliary vacuum, including the periodic sector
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

def awayCost (p : Cell L) (s r m n : ℕ) (a : ℝ) :=
  cropCost p s m n a + 2*(Real.pi/2 * ((pins p r).card*(2*(2*a))))

theorem away_low (hL : 2 ≤ L) (hl : Even L)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (ht : 0 < t) (hu : u ≤ loopEnergy g x y κ + 4*t)
    (d : Chart (exactH L x y κ)) (h : Away p l T) (hg : h.change g = k)
    (hX : Local (p,false) s X) (hs : s < L/2) (hnc : MaskCost n c)
    (hm : 60 ≤ m) (hj : n ≤ m) (hw' : m ≤ w) (hr : s+m*(4*(2*w)) ≤ r) (hlr : r+2*w+1 ≤ l) :
    ‖dress T (lowPart d u g) * (process k p P (hardAt k x y κ t) X - X) *
      dress T (lowPart d u g)‖ ≤ awayCost p s r m n (spent c t n w)*‖X‖ := by
  have hY := Swap.proj_norm (part_proj hL d u g)
  have hf := travel_faint hx hy hk ht h hg hY (sector_rows hL ht hu d) hnc (by omega) (hj.trans hw') hlr
  have hz : sector k * dress T (lowPart d u g) = dress T (lowPart d u g) := by
    rw [← hg,← h.on_sector,← dress_mul h.unit,part_in]
  have hv := hnc.mask_travel hL hx hy hk (by omega) (hj.trans hw') ht (by linarith : t ≤ 2*t) p r k
  have he := core_to_full hL hl hp hn hX hs hv hr hm hj (slice_high hL hp ht)
    ((norm_dress h.unit _).le.trans hY) hz hf
  rw [Matter.dress_star,(part_proj hL d u g).isSelfAdjoint.star_eq] at he
  exact he

theorem away_shift (h : Away p l T) (hg : h.change g = k)
    (hX : Local (p,false) s X) (hs : s ≤ l)
    (hZ : Local (p,false) l Y) (hR : sector g * R = R) (hr : R.IsHermitian)
    (hN : ‖R‖ ≤ 1) (P : Obs L) (G : Op (Pin L))
    (ha : ‖dress T R * (process k p P G X - X) * dress T R‖ ≤ a)
    (hb : ‖compressAt k Y - centered k p P G X‖ ≤ b) :
    ‖R * (Y + mean P X • (1:Obs L) - X) * R‖ ≤ b+a := by
  have hz : sector k * dress T R = dress T R := by rw [← hg,← h.on_sector,← dress_mul h.unit,hR]
  have hh := congrArg star hz
  rw [star_mul,(sector_proj _).isSelfAdjoint.star_eq,Matter.dress_star,hr.star_eq] at hh
  have hu : Local (p,false) l X := fun j hj => hX j (hs.trans_lt hj)
  rw [← norm_dress h.unit,dress_mul h.unit,dress_mul h.unit,dress_sub,dress_add,h.fixes hu,h.fixes hZ,
    dress_smul,dress_one h.unit]
  have he : dress T R * (Y + mean P X • (1:Obs L) - X) * dress T R =
      dress T R * (compressAt k Y - centered k p P G X) * dress T R +
      dress T R * (process k p P G X - X) * dress T R := by
    simp only [compressAt,centered,sub_mul,mul_sub,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,
      mul_one,← mul_assoc,hh]
    simp only [mul_assoc,hz]
    abel
  rw [he]
  have hv := (norm_dress h.unit R).le.trans hN
  exact (norm_add_le _ _).trans (add_le_add ((contract_right hv _).trans
    ((contract_left hv _).trans hb)) ha)

end Soft
end Kitaev
