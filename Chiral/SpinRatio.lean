module

public import Chiral.VacuumWave

/-!
# Comparison on the spin vacuum of one local cubic coefficient with chirality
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

def spinPaths (g : Gauge L) (i : Site L) := -(Coupled.six (pathTerm (exactRay g) i))

def spinThree (i : Site L) := -(∑ a, tripleSpin i a)

def spinValue (g : Gauge L) (P : Obs L) (f : Site L → ℝ) (i : Site L) :=
  coefficient (averageState P) (pivot g f i) (kinetic g) (linkAt (rails g) i) (fixedRay g i)

theorem path_sum_same (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (i : Site L) :
    Same (sector g) (spinPaths g i) (sixPath (linkAt (rails g) i) (fixedRay g i)) := by
  have hh (a b c : Axis) := (path_same hL hl hg hp i a b c).add (path_same hL hl hg hp i c b a)
  have he := ((hh 0 1 2).add (hh 1 2 0)).add (hh 2 0 1)
  convert he using 1
  · simp [spinPaths,Coupled.six,Fin.sum_univ_three,distinct]
    abel
  rfl

theorem triple_sum_same (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (i : Site L) :
    Same (sector g) (spinThree i) (three (linkAt (rails g) i)) := by
  have hh := explicit_same hl hg hp i
  rw [spinThree,Fin.sum_univ_three,neg_add,neg_add]
  exact ((hh 0).add (hh 1)).add (hh 2)

def readout (P X Y V : Obs L) := mean (averageState P) (pairD X Y (P * V * P))

theorem local_ratio (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) {P : Obs L} (hP : VacuumBlock g 1 1 P)
    {f k l : Site L → ℝ} (hf : Silent i f) (hk : Drive i f k x) (hl' : Drive i f l y) :
    let X := induce (rails g) f k
    let Y := induce (rails g) f l
    Commute X P ∧ Commute Y P ∧
    readout P X Y (spinThree i) = 3 * Complex.I ∧
    readout P X Y (spinPaths g i) =
      ((2 * spinValue g P f i:ℝ):ℂ) * readout P X Y (spinThree i) := by
  have hS : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hz := ((hP.2.2 P).mp hP.1.isIdempotentElem.eq).1
  have hc := rail_legs hp
  have hw := physical_system hL hl hg hp hf
  have hx := hk.wave hf hc (sector_herm _) (rail_comm g) x_sum (loopEnergy g 1 1 0)
  have hy := hl'.wave hf hc (sector_herm _) (rail_comm g) y_sum (loopEnergy g 1 1 0)
  have ht := attach_pair hc (wave_unit hc hf.2.1) hx.herm hy.herm
  have hu := vacuum_wave hS hl hg hp hP hx
  have hv := vacuum_wave hS hl hg hp hP hy
  have hs := average_state hP.1 hP.2.1
  have he := (triple_sum_same hl hg hp i).pair_mean hP.1 hz hu hv
  refine ⟨hu,hv,he.trans (explicit_sum hw hx hy ht hs),?_⟩
  exact ((path_sum_same hL hl hg hp i).pair_mean hP.1 hz hu hv).trans
    ((ratio hw hx hy ht hs).trans (congrArg (_ * ·) he.symm))

end Wick
end Kitaev
