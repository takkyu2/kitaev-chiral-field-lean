module

public import Chiral.RailBond

/-!
# Restriction of the physical one-flux-pair inverse to the same loop sector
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

theorem rail_link_comm (g : Gauge L) (i : Site L) (a : Axis) :
    Commute (linkAt (rails g) i a) (sector g) := by
  have hx : Commute (star (rails g i)) (sector g) := by
    have hh := congrArg star (rail_comm g i).eq
    rw [star_mul,star_mul,(sector_proj g).isSelfAdjoint.star_eq] at hh
    exact hh.symm
  exact (hx.mul_left (rail_comm g _)).smul_left _

theorem kinetic_comm (hl : Even L) (hg : nflux g = 0) (hp : periodic g) :
    Commute (kinetic g) (sector g) := by
  rw [kinetic_eq hl hg hp]
  exact (form_sector _ _).sub_left ((Commute.one_left _).smul_left _)

def costOp (g : Gauge L) (i : Site L) (a : Axis) :=
  shifted (kinetic g) (linkAt (rails g) i) a

def realCost (g : Gauge L) (i : Site L) (a : Axis) :=
  pull (offsetH L 1 1 0 (loopEnergy g 1 1 0)) i a

def exactRay (g : Gauge L) := ray L 1 1 0 (loopEnergy g 1 1 0)
def edgeRay (g : Gauge L) (i : Site L) (a : Axis) := pull (exactRay g) i a
def fixedRay (g : Gauge L) (i : Site L) (a : Axis) := sector g * edgeRay g i a * sector g

theorem cost_comm (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (i : Site L) (a : Axis) : Commute (costOp g i a) (sector g) :=
  (kinetic_comm hl hg hp).add_left (((Commute.sum_left _ _ _
    (fun b _ => rail_link_comm g i b)).sub_left (rail_link_comm g i a)).smul_left _)

theorem realCost_sector (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (i : Site L) (a : Axis) : realCost g i a * sector g = costOp g i a * sector g := by
  have ha (b : Axis) : exchange 1 1 b = 1 := by fin_cases b <;> rfl
  have hd : defect (exchange 1 1) i a = (2:ℂ) • ((∑ b, arm i b)-arm i a) := by
    have he (b : Axis) :
        (if b = a then 0 else (2*exchange 1 1 b) • arm i b) =
          (2:ℂ) • (arm i b - if b = a then arm i b else 0) := by
      rw [ha,mul_one]
      split <;> simp [two_smul]
    simp only [defect,he,← Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  rw [realCost,offsetH,exactH,pull_static,hd,costOp,shifted,add_mul,add_mul,
    kinetic_sector hL hl hg hp,offsetH,exactH]
  simp only [Matrix.smul_mul,sub_mul,Finset.sum_mul,rail_arm hl hg hp]

theorem realCost_star (hL : 2 ≤ L) (g : Gauge L) (i : Site L) (a : Axis) :
    star (realCost g i a) = realCost g i a := by
  have hh : star (exactH L 1 1 0) = exactH L 1 1 0 := spinH_hermitian hL _ _ _ _
  rw [realCost,pull,offsetH,star_mul,star_mul,star_sub,hh,star_smul,star_trivial (loopEnergy _ _ _ _),
    star_one,show star (σ i a) = σ i a from σ_hermitian _ _,mul_assoc]

theorem cost_star (hp : periodic g) (i : Site L) (a : Axis) :
    star (costOp g i a) = costOp g i a := by
  simp only [costOp,shifted,kinetic,star_add,star_sub,star_smul,star_sum,star_ofNat,
    free_star (rail_legs hp),link_star (rail_legs hp)]

theorem cost_transfer (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (i : Site L) (a : Axis) : costOp g i a * sector g = sector g * realCost g i a := by
  have ht := congrArg star (realCost_sector hL hl hg hp i a)
  rw [star_mul,star_mul,realCost_star hL,cost_star hp,(sector_proj g).isSelfAdjoint.star_eq] at ht
  exact (cost_comm hl hg hp i a).eq.trans ht.symm

end Wick
end Kitaev
