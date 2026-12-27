module

public import Chiral.RibbonReverse
public import Chiral.BandDissipation

/-!
# Leakage from the isolated band controlled by a local commutator
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Frequency
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}
variable {u t : Ket d} {z : ℂ}
variable {H : Op d} {F : Frame d} {w₀ M g η : ℝ}

theorem adj_bracket (hx : ‖X‖ ≤ 1) (H : Op d) : ‖star X * bracket H X‖ ≤ 2*‖H‖ := by
  apply (norm_mul_le _ _).trans
  rw [norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans
    ((bracket_le _ _).trans (mul_le_of_le_one_right (by positivity) hx))

theorem leakage [Nonempty d] (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hd : 4 ≤ Fintype.card d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu' : act (band F) u = u) (hv' : act (band F) v = v) (hr : InBand F (pure v))
    (hg : 0 < g) (hg' : g ≤ E H 4-E H 3) (hw : E H 3-E H 1 ≤ η)
    (hx : ‖X‖ ≤ 1) (h : ‖act X u-v‖ ≤ η)
    (hm : ‖mean (pure v) (star X * bracket H X) - mean (pure u) (star X * bracket H X)‖ ≤
      η * ‖star X * bracket H X‖)
    (hb : 4 * ‖H‖ * η + 3 * η ≤ g*δ) :
    ‖act X v‖^2-‖act (band F) (act X v)‖^2 ≤ δ := by
  have he := forward_cost hf hu hv hu' hv' (Excitation.narrow hh hf hd hw) hx h
  have hn := (norm_nonneg _).trans h
  have hp := Excitation.dissipation hh hf hd hr hg' hw X
  rw [act_sq,pure_expect v X (band_proj F)] at hp
  have ht := (Complex.re_le_norm _).trans (hm.trans (mul_le_mul_of_nonneg_left
    (adj_bracket hx H) hn))
  rw [Complex.sub_re] at ht
  apply le_of_mul_le_mul_left _ hg
  have hs : ‖X‖^2 ≤ 1 := by nlinarith [norm_nonneg X]
  linarith only [(Complex.re_le_norm _).trans he,hp,ht,hb,mul_le_of_le_one_right hn hs]

end Ribbon
end Kitaev
