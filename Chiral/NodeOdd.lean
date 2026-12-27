module

public import Chiral.NodeDual

/-!
# Normalization of the chiral correction from a star and its inversion
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

def massPart (x y : ℝ) (M : Table) := (imbalance M).re / (-8*Bloch.strength x y)

theorem massPart_bound (hx : Near x) (hy : Near y)
    (hh : ∀ l, ‖diag M l‖ ≤ u) : |massPart x y M| ≤ u := by
  have hs : 8 ≤ |-8*Bloch.strength x y| :=
    le_trans (by linarith [(strength_bounds hx hy).1] : 8 ≤ -(-8*Bloch.strength x y)) (neg_le_abs _)
  rw [massPart,abs_div,div_le_iff₀ (by linarith : 0 < |-8*Bloch.strength x y|)]
  apply ((Complex.abs_re_le_norm _).trans (norm_sub_le _ _)).trans
  have ht := (norm_nonneg _).trans (hh true)
  linarith only [ht,hh true,hh false,mul_le_mul_of_nonneg_left hs ht]

theorem Sound.mass_eq (ha : Sound x y A M) (hx : Near x) (hy : Near y) (hh : Actual A) :
    (massPart x y M:ℂ)*diag (threeWave x y) true = imbalance M := by
  have hy' : -8*Bloch.strength x y ≠ 0 := by linarith [(strength_bounds hx hy).1]
  have he : star (imbalance M) = imbalance M := by
    rw [imbalance,star_sub,ha.diag_real hx hy hh,ha.diag_real hx hy hh]
  have hs : ((imbalance M).re:ℂ) = imbalance M := by
    have hi := congrArg Complex.im he
    rw [Complex.star_def,Complex.conj_im] at hi
    apply Complex.ext
    · rfl
    rw [Complex.ofReal_im]; linarith
  rw [three_diag hx hy,massPart,← show ((-8*Bloch.strength x y:ℝ):ℂ) =
    -8*↑(Bloch.strength x y) by push_cast; rfl,← Complex.ofReal_mul,div_mul_cancel₀ _ hy',hs]

theorem Sound.chiral_diag (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hh : Actual A) (l : Bool) :
    diag (joinTable M-(massPart x y M:ℂ) • joinTable (threeWave x y)) l = 0 := by
  have hu : diag (threeWave x y) false = 0 := (three_empty _ _ _ _ _).1
  change diag (joinTable M) l-(massPart x y M:ℂ)*diag (joinTable (threeWave x y)) l = 0
  rw [ha.join_diag hx hy,(sound_threeSum _ _).join_diag hx hy]
  have hv := ha.mass_eq hx hy hh
  unfold imbalance at hv
  cases l <;> simp only [Bool.not_false,Bool.not_true,hu]
  · linear_combination hv
  linear_combination -hv

theorem Sound.chiral (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hh : Actual A) (hz : ∀ l e f, M e l f (!l) = 0)
    (hv : Localized (PlaneSpin.join A-(massPart x y M:ℂ) • PlaneSpin.join threeSum) 6 d) :
    Sound x y (PlaneSpin.blur x y (PlaneSpin.join A-(massPart x y M:ℂ) • PlaneSpin.join threeSum)) 0 := by
  have hu := ((sound_threeSum x y).join hx hy).smul (massPart x y M)
  apply ((ha.join hx hy).sub hu).clear hx hy (hh.join.sub (actual_three.join.smul _))
    (ha.chiral_diag hx hy hh) _ hv
  have hv' := hz false false true
  have hw := hz true true false
  simp [ab,joinTable,(three_empty x y false true true).1,(three_empty x y true false true).2,
    show M false false true true = 0 from hv',show M true true false false = 0 from hw]

end PlaneSpin
end Kitaev
