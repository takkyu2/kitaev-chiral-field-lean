module

public import Chiral.Fermi
public import Chiral.FermiRate
public import Chiral.PhysicalCone

/-!
# Volume-free commutators and two-point bounds at fixed distance
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

theorem local_energy (hi : Layer V 1 a) (hj : Local i 0 W) :
    ‖bracket V W‖ ≤ 32 * a * ‖W‖ := by
  have ha := hi.nonneg
  obtain ⟨T,rfl,hT⟩ := hi
  let S := Propagation.cells i.1 1
  have he : bracket (∑ p, T p) W = ∑ p ∈ S, bracket (T p) W := by
    simp only [bracket,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro p _ hp
    have hh := lt_of_not_ge (mt cells_mem.mpr hp)
    exact sub_eq_zero.mpr (hj.far (hT p).loc (by simpa using hh)).symm.eq
  have hc : (S.card:ℝ) ≤ 16 := by
    exact_mod_cast (cells_card i.1 1).trans (by norm_num : 4 * (1+1:ℕ)^2 ≤ 16)
  rw [he]
  apply (norm_sum_le _ _).trans
  have hb (p : Cell L) (_ : p ∈ S) : ‖bracket (T p) W‖ ≤ 2*a*‖W‖ :=
    (bracket_le _ _).trans (by have := (hT p).size; gcongr)
  apply (Finset.sum_le_card_nsmul S _ _ hb).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*a*‖W‖)).trans_eq (by ring)

def factor (a g : ℝ) := 2*64*(1+g) + 6*(4+64*a)

theorem factor_ge (ha : 0 ≤ a) (hg : 0 ≤ g) : 2 ≤ factor a g := by unfold factor; linarith

theorem decay (hd : 4 ≤ Fintype.card d) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hg : 0 < g) (hgap : g ≤ E H 4 - E H 3) (hr : 0 < r)
    (hA : ‖A‖ ≤ 2) (hB : ‖B‖ = 1) (ha : 0 ≤ a)
    (hw : ‖band F*A*band F‖ ≤ 2*s) (hx : ‖bracket H A‖ ≤ 64*a)
    (h : ∀ t, ‖bracket B (evolve H t A)‖ ≤ 64 * exp (v*|t|-r)) :
    ‖band F * (A*B) * band F‖ ≤ factor a g * exp (-(exponent v g*r)) + 12*s := by
  apply (fermi hd hh hf hg hgap (width_pos v hr) (ceiling_pos r) (by norm_num) h).trans
  rw [hB,mul_one,price]
  have ht := mul_le_mul hA (tail_bound v g hr.le) (tail_pos _ _).le (by norm_num)
  have hu := mul_le_mul hx (ceiling_bound v g hr.le) (inv_nonneg.mpr (ceiling_pos _).le)
    (by positivity)
  unfold factor
  linarith only [ht,hu,hw,speed_bound v hg.le (show (0:ℝ) ≤ 64 by norm_num) hr.le]

end Thermal
end Kitaev
