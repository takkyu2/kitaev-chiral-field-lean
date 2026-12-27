module

public import Chiral.Unwind

/-!
# Physical bond identities after unwinding and the common vacuum floor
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

theorem rail_product (hp : periodic g) (p q : Cell L) :
    (-Complex.I) • (star (rails g (p,false)) * rails g (q,true)) =
      (phaseFix g p * phaseFix g q) • (segment p q * az q) := by
  change (-Complex.I) • (star (phaseFix g p • leg (Sum.inl p)) *
    (phaseFix g q • leg (Sum.inr q))) = _
  rw [star_smul,phase_star hp,Matrix.smul_mul,Matrix.mul_smul,leg_AB,← mul_smul (phaseFix g p) (phaseFix g q),
    smul_comm (-Complex.I),smul_smul (-Complex.I),neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem rail_dimer (hp : periodic g) (p : Cell L) :
    linkAt (rails g) (p,false) 2 = az p := by
  rw [link_foot (rail_legs hp)]
  change (-Complex.I) • (star (rails g (p,false)) * rails g (p+0,true)) = _
  rw [add_zero,rail_product hp,phase_sq hp,one_smul,Paths.segment,(stem_path p).unit.1,one_mul]

theorem rail_edge (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (p : Cell L) (b : Bool) : linkAt (rails g) (p,false) (axis b) =
    sg (g (p,b)) • (segment p (p+step b) * az (p+step b)) := by
  rw [link_foot (rail_legs hp)]
  have ht : offset L (axis b) = step b := by cases b <;> rfl
  rw [ht]
  exact (rail_product hp p (p+step b)).trans (by rw [phase_next hl hg hp])

theorem rail_arm (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (i : Site L) (a : Axis) : linkAt (rails g) i a * sector g = arm i a * sector g := by
  have ht (p : Cell L) (b : Bool) :
      linkAt (rails g) (p,false) (axis b) * sector g = pair (bond L p (axis b)) (axis b) * sector g :=
    by rw [rail_edge hl hg hp,← edge_bond,edge_joint]
  have he : linkAt (rails g) i a = linkAt (rails g) (foot i a,false) a := by
    rw [link_foot (rail_legs hp),link_foot (rail_legs hp)]
    rfl
  rw [he,← arm_foot]
  generalize foot i a = q
  fin_cases a
  · exact ht q false
  · exact ht q true
  change linkAt _ (q,false) 2 * _ = sa q 2 * sb (q+0) 2 * _
  rw [rail_dimer hp,add_zero]; rfl

theorem rail_hopping (hl : Even L) (hg : nflux g = 0) (hp : periodic g) (a : Axis) :
    hopping (rails g) a = form leg (hop g a) := by
  have he : hopping (rails g) a = -(∑ p : Cell L, linkAt (rails g) (p,false) a) := by
    simp [hopping,linkAt,signAt,nbr,Finset.smul_sum]
  rw [he]
  have hb (b : Bool) :
      -(∑ p : Cell L, linkAt (rails g) (p,false) (axis b)) = form leg (hop g (axis b)) := by
    have ht : hop g (axis b) = Matter.link (shift L b g) := by cases b <;> rfl
    rw [ht,form_link (shift_real b g)]
    simp only [rail_edge hl hg hp,shift,shift_entry,ite_smul,zero_smul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  fin_cases a
  · exact hb false
  · exact hb true
  change -(∑ p : Cell L, linkAt (rails g) (p,false) 2) = form leg (Matter.link (1:Op (Cell L)))
  simp only [rail_dimer hp,form_one]

def kinetic (g : Gauge L) := free (rails g) (loopEnergy g 1 1 0)

theorem kinetic_eq (hl : Even L) (hg : nflux g = 0) (hp : periodic g) :
    kinetic g = form leg (matrix g 1 1 0) - loopEnergy g 1 1 0 • (1:Obs L) := by
  rw [kinetic,free,Fin.sum_univ_three,matrix,Matter.generator,Matter.kinetic]
  simp only [rail_hopping hl hg hp,one_smul,zero_smul,add_zero,map_add]
  change _ = form leg (hop g 2) + form leg (hop g 0) + form leg (hop g 1) - _
  abel

theorem kinetic_pos (hl : Even L) (hg : nflux g = 0) (hp : periodic g) : 0 ≤ kinetic g := by
  rw [kinetic_eq hl hg hp,sub_nonneg]
  exact (legs L).vacuum_bound (matrix_star _ _ _ _) (matrix_skew _ _ _ _)

theorem kinetic_sector (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g) :
    kinetic g * sector g = offsetH L 1 1 0 (loopEnergy g 1 1 0) * sector g := by
  rw [kinetic_eq hl hg hp,offsetH,sub_mul,sub_mul,form_exact hL]

end Wick
end Kitaev
