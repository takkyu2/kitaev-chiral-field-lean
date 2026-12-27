module

public import Chiral.RailInverse

/-!
# A spin realization of the star with the genuine positive inverse
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Paths Majorana Coupled Patch FluxBound Frequency
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Site L} {p : Cell L}

open Bloch

theorem edgeRay_spec (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (i : Site L) (a : Axis) :
    realCost g i a * edgeRay g i a * sector g = sector g ∧
    edgeRay g i a * realCost g i a * sector g = sector g ∧
    0 ≤ edgeRay g i a ∧ ‖edgeRay g i a‖ ≤ 400000 := by
  have hS : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hz := flat_sector hS hg
  have hm : |(0:ℝ)| ≤ maxMass 80 := by rw [abs_zero]; exact (maxMass_pos _).le
  have he := sub_le_iff_le_add'.mp
    (abs_le.mp (torus_flat hL near_one near_one (hm.trans (maxMass_le _)) hg)).2
  obtain ⟨_,_,h₁,h₂,_,hn,hb⟩ := pull_properties hL hl near_one near_one hm he i a
  have aux {X : Obs L} (h : X * flat L = flat L) : X * sector g = sector g := by
    rw [← hz,← mul_assoc,h]
  exact ⟨aux h₁,aux h₂,hn,hb⟩

theorem fixedRay_support (g : Gauge L) (i : Site L) (a : Axis) :
    sector g * fixedRay g i a = fixedRay g i a := by
  rw [fixedRay,← mul_assoc,← mul_assoc,(sector_proj _).isIdempotentElem.eq]

theorem fixedRay_star (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (i : Site L) (a : Axis) : star (fixedRay g i a) = fixedRay g i a := by
  have he : star (edgeRay g i a) = edgeRay g i a := (edgeRay_spec hL hl hg i a).2.2.1.isSelfAdjoint
  rw [fixedRay,star_mul,star_mul,he,(sector_proj _).isSelfAdjoint.star_eq,mul_assoc]

theorem fixedRay_inv (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (i : Site L) (a : Axis) :
    costOp g i a * fixedRay g i a = sector g := by
  have hS : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  rw [fixedRay,← mul_assoc,← mul_assoc,cost_transfer hS hl hg hp,mul_assoc (sector g),
    mul_assoc (sector g),(edgeRay_spec hL hl hg i a).1,(sector_proj _).isIdempotentElem.eq]

theorem ray_eq (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (i : Site L) (a : Axis) :
    edgeRay g i a * sector g = fixedRay g i a := by
  have hS : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have he : realCost g i a * fixedRay g i a = sector g := by
    rw [← fixedRay_support,← mul_assoc,realCost_sector hS hl hg hp,mul_assoc,fixedRay_support,
      fixedRay_inv hL hl hg hp]
  have ht := congrArg (· * fixedRay g i a) (edgeRay_spec hL hl hg i a).2.1
  rwa [mul_assoc _ (sector g),fixedRay_support,mul_assoc,he] at ht

def pivot (g : Gauge L) (f : Site L → ℝ) (i : Site L) := arrow (rails g) f i

theorem physical_system (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) {f : Site L → ℝ} (hf : Silent i f) :
    StarSystem (sector g) (kinetic g) (pivot g f i) (linkAt (rails g) i) (fixedRay g i) :=
  ⟨sector_proj g,kinetic_pos hl hg hp,spoke_reflect (rail_legs hp) hf.2.1 hf.2.2.1,
   attach_comm (sector_herm _) (wave_commute (rail_comm g) _) (rail_comm _ _),
   link_star (rail_legs hp) i,rail_link_comm g i,hf.flips (rail_legs hp),
   hf.spread (rail_legs hp) _,fixedRay_star hL hl hg i,fixedRay_support g i,
   fixedRay_inv hL hl hg hp i⟩

end Wick
end Kitaev
