module

public import Chiral.PhysicalCone

/-!
# Energy commutators for arbitrary operators on cell balls
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Frequency Propagation Paths WeakSpin Filter Topology
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {i j : Site L} {r s : ℕ}
variable {A B R H : Obs L} {D : Frame (Space L)} {Q : Input}
variable {a F e M g u v w t z : ℝ}

/-- Distance between the supports estimated from the two cell balls. -/
def outside (i j : Site L) (r s : ℕ) := separation i j - (r+s)

/-- The first radius enters through the number of cells intersecting the support. -/
def energyCost (a : ℝ) (r : ℕ) := 8*((r:ℝ)+2)^2*a

theorem energy_bound (hi : Layer H 1 a) (hj : Local i r A) :
    ‖bracket H A‖ ≤ energyCost a r * ‖A‖ := by
  have ha := hi.nonneg
  obtain ⟨T,rfl,hT⟩ := hi
  let S := Propagation.cells i.1 (r+1)
  have he : bracket (∑ p, T p) A = ∑ p ∈ S, bracket (T p) A := by
    simp only [bracket,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro p _ hp
    have hh := lt_of_not_ge (mt cells_mem.mpr hp)
    exact sub_eq_zero.mpr (hj.far (hT p).loc hh).symm.eq
  have hc : (S.card:ℝ) ≤ 4*((r:ℝ)+2)^2 := by
    have hc' : S.card ≤ 4*(r+2)^2 := cells_card i.1 (r+1)
    exact_mod_cast hc'
  rw [he]
  apply (norm_sum_le _ _).trans
  have hb (p : Cell L) (_ : p ∈ S) : ‖bracket (T p) A‖ ≤ 2*a*‖A‖ :=
    (bracket_le _ _).trans (by have := (hT p).size; gcongr)
  apply (Finset.sum_le_card_nsmul S _ _ hb).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*a*‖A‖)).trans_eq
    (by unfold energyCost; ring)

theorem cone_bound (hh : H.IsHermitian) (hv : Speed H 1 v) (hi : Local i r A)
    (hj : Local j s B) (hd : 0 < outside i j r s) (t : ℝ) :
    ‖bracket B (evolve H t A)‖ ≤
      32*((s:ℝ)+1)^2 * ‖B‖ * ‖A‖ * Real.exp (v*|t| - outside i j r s) := by
  apply (local_cone hh hv zero_le_one hi hj t).trans_eq
  have hd' : r+s ≤ separation i j := le_of_lt (Nat.sub_pos_iff_lt.mp hd)
  rw [outside,Nat.cast_sub hd',Nat.cast_add,one_mul,one_mul]
  ring_nf

end Clustering
end Kitaev
