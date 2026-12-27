module

public import Chiral.TriadPauli
public import Chiral.CutoffMap
public import Chiral.SpinLayer

/-!
# The Pauli projection of the transported local chirality
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Propagation Continuation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {U R : Obs L} {d : ℕ → ℝ}

def probe (U : Obs L) (r : ℕ) :=
  Propagation.cut (0,false) (1+r) (dress U (operator L))

theorem short (L : ℕ) [NeZero L] : Piece (0,false) 1 (operator L) 3 := by
  refine (Piece.sum (triple_piece 0 false)).mono ?_
  simp [Axis]

theorem herm (hL : 2 ≤ L) : (operator L).IsHermitian := by
  unfold operator Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (triple_reflect hL _ i).herm.eq

theorem probe_spec (hL : 2 ≤ L) (hu : U ∈ unitary (Obs L)) (r : ℕ) :
    Local (0,false) (1+r) (probe U r) ∧ (probe U r).IsHermitian ∧ ‖probe U r‖ ≤ 3 := by
  obtain ⟨ha,_,hb,hc⟩ := cut_spec ((0 : Cell L),false) (1+r) (dress U (operator L))
  refine ⟨ha,?_,hb.trans ((norm_dress hu _).le.trans (short L).size)⟩
  have hh : star (dress U (operator L)) = dress U (operator L) := (dress_herm U (herm hL)).eq
  rw [hh] at hc
  exact hc.symm

theorem tail (hd : ∀ n, 0 ≤ d n) (hl : LocalMap U d) (n r : ℕ) :
    ‖dress U (operator L)-probe U r‖ * ((r:ℝ)+1)^n ≤ 96*d n := by
  obtain ⟨Y,hy,_,he⟩ := hl _ _ r n _ (short L).loc
  have ht : ‖dress U (operator L)-probe U r‖ ≤ 2 * ‖dress U (operator L)-Y‖ :=
    loss_app hy _
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((r:ℝ)+1)^n)).trans
  rw [mul_assoc]
  have hh := mul_le_mul_of_nonneg_left (short L).size (hd n)
  norm_num at he
  linarith only [he,hh]

theorem read_error (hd : ∀ n, 0 ≤ d n) (hl : LocalMap U d) (hr : State R)
    (n r : ℕ) :
    |(mean R (dress U (operator L))).re - (mean R (probe U r)).re| ≤
      96*d n / ((r:ℝ)+1)^n := by
  rw [← Complex.sub_re,← mean_sub]
  exact (Complex.abs_re_le_norm _).trans ((norm_mean_le hr _).trans
    ((le_div_iff₀ (by positivity : 0 < ((r:ℝ)+1)^n)).mpr (tail hd hl n r)))

end Triad
end Kitaev
