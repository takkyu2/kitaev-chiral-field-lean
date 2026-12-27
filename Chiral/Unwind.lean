module

public import Chiral.EvenWaves

/-!
# Removing periodic link signs exactly, including both torus seams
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

def clear (L : ℕ) : Gauge L := fun _ => false

omit [NeZero L] in
theorem clear_per (L : ℕ) : periodic (clear L) := by simp [periodic,wind,clear,sg]

theorem clear_flat (L : ℕ) [NeZero L] : nflux (clear L) = 0 := by
  apply (flat_iff _ _).mp
  intro r
  simp [clear,bad]

omit [NeZero L] in
theorem untwist (hp : periodic g) (b : Bool) (p : Cell L) :
    route g b p = -sg (g (p,b)) := by
  have he : wind g b = 1 := by cases b; exact hp.1; exact hp.2
  rw [route,Paths.twist,ite_eq_left he,neg_one_mul]

omit [NeZero L] in
theorem gauge_sq (hp : periodic g) (p : Cell L) : gaugePhase g p * gaugePhase g p = 1 := by
  rw [gaugePhase,Patch.path,mul_mul_mul_comm,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  simp only [untwist hp,neg_mul_neg,sg_mul,Bool.xor_self,show sg false = 1 from rfl,
    Finset.prod_const_one,one_mul]

def phaseFix (g : Gauge L) (p : Cell L) := gaugePhase g p * gaugePhase (clear L) p

omit [NeZero L] in
theorem phase_sq (hp : periodic g) (p : Cell L) : phaseFix g p * phaseFix g p = 1 := by
  rw [phaseFix,mul_mul_mul_comm,gauge_sq hp,gauge_sq (clear_per L),one_mul]

omit [NeZero L] in
theorem phase_star (hp : periodic g) (p : Cell L) : star (phaseFix g p) = phaseFix g p := by
  have he := sq_eq_one_iff.mp (show phaseFix g p ^ 2 = 1 by rw [sq,phase_sq hp])
  rcases he with h|h <;> simp [h]

theorem phase_next (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (p : Cell L) (b : Bool) :
    phaseFix g p * phaseFix g (p+step b) = sg (g (p,b)) := by
  have hn : phaseFix g (p+step b) = phaseFix g p * sg (g (p,b)) := by
    rw [phaseFix,phaseFix,gauge_step hl hg,gauge_step hl (clear_flat L),untwist hp,
      untwist (clear_per L),show sg (clear L (p,b)) = 1 from rfl]
    ring
  rw [hn,← mul_assoc,phase_sq hp,one_mul]

def point (i : Site L) : Pin L := if i.2 then Sum.inr i.1 else Sum.inl i.1

omit [NeZero L] in
theorem point_inj (L : ℕ) : Function.Injective (point (L := L)) := by
  rintro ⟨p,b⟩ ⟨q,c⟩
  cases b <;> cases c <;> simp [point]

def rails (g : Gauge L) (i : Site L) := phaseFix g i.1 • leg (point i)

theorem rail_legs (hp : periodic g) : Legs (rails g) where
  unit i := by
    constructor <;> simp only [rails,star_smul,phase_star hp,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,phase_sq hp,one_smul,((legs L).unit _).1,((legs L).unit _).2]
  skew i j hij := by
    simp only [rails,star_smul,phase_star hp,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [(legs L).skew _ _ ((point_inj L).ne hij),mul_comm (phaseFix g j.1),smul_neg]

theorem rail_comm (g : Gauge L) (i : Site L) : Commute (rails g i) (sector g) :=
  (leg_sector g (point i)).smul_left _

end Wick
end Kitaev
