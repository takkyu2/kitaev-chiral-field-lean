module

public import Chiral.SpokeDual
public import Chiral.Residual

/-!
# From four residuals to the sharp interval with the full-sector resolvent
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Wick
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {E G : Axis → Op d} {a : Axis} {F w z j k y : Op d}

/-- All entries use the original spin matrices and the same vacuum state. -/
structure Fit (R P T A : Op d) (E : Axis → Op d) (a : Axis)
    (w z F j k : Op d) : Prop where
  primal : Trial R P T A E a w z (1625/10^6) (103/10^4)
  dualZ : let D := firstDefect F (price T E a) j
          gram R 1 D D ≤ (155/1000)^2
  dualW : let D := nextDefect A (price T E a) j k
          gram R 1 D D ≤ (192/100)^2
  value : testValue R z F (residualZ P T A E a w z) (residualW P T A E a w) j k ∈
            Set.Icc (611966/1000) (611973/1000)

variable [Nonempty d]

theorem control (h : StarSystem P T A E G) (hc : EdgeClifford E)
    (hr : State R) (hi : ‖termR A G a‖ ≤ 100000/21904)
    (hf : Fit R P T A E a w z F j k)
    (hz : gram R (metric T E) z y = gram R 1 z F)
    (hx : gram R (metric T E) (termZ A E G a-z) y = gram R 1 (termZ A E G a-z) F) :
    let X := termZ A E G a
    gram R (metric T E) (X-z) (X-z) ≤ 1/10 ∧
    firstVariation R (metric T E) X z y ∈ Set.Icc (61188/100) (61206/100) := by
  have hd := h.residual (s := 40/1000) (r := 183/1000) (u := 316/1000)
    hr hc (by norm_num) (by norm_num) (by norm_num) hi hf.primal
    (by norm_num) (by norm_num) (by norm_num)
  have hw : price T E a * (termW P A E G a-w) = residualW P T A E a w := by
    rw [mul_sub,h.solveW,residualW]
  have he : gram R 1 (termW P A E G a-w) (termW P A E G a-w) ≤ (742/10^5)^2 := by
    rw [h.errorW a hf.primal.1]
    exact (gram_prod_bound hr hi hf.primal.2.2.1).trans (by norm_num)
  have hh : star (price T E a) = price T E a := by
    simp only [price,star_add,star_smul,star_ofNat,h.links,h.tstar]
  have hv := dual_estimate hr h.astar hh (h.errorZ a w z) hw hz hx
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd.1 he hf.dualZ hf.dualW
  refine ⟨hd.2.trans (by norm_num),?_⟩
  constructor <;> linarith only [abs_le.mp hv,hf.value.1,hf.value.2]

end Defect.Spokes
end Kitaev
