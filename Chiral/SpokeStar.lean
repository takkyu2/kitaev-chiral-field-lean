module

public import Chiral.SpokeVacuum
public import Chiral.StarSystem
public import Chiral.Gram

/-!
# Invariance under the exact two resolvents and the angular metric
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

variable {a : Axis} {E G : Axis → Op d}

/-- Stability under three generators and sector projection is enough for the
    exact two-resolvent vector. No expansion in the defect strength is used. -/
theorem star_solution (h : StarSystem P T A E G)
    (hp : Preserves M P) (ht : Preserves M T) (ha : Preserves M A)
    (he : Preserves M (E a)) : Preserves M (termZ A E G a) := by
  have hs : Preserves M (shifted T E a) := by
    have h₀ := (ha.mul (ht.add (he.scale 2))).mul ha
    rwa [← h.sandwich,← mul_assoc,← mul_assoc,h.center.sq,one_mul,mul_assoc,
      h.center.sq,mul_one] at h₀
  have hc : P * shifted T E a = shifted T E a * P := by
    calc
      _ = shifted T E a * G a * shifted T E a := by rw [h.solve]
      _ = _ := by rw [mul_assoc,h.solve_rev]
  have hg := hs.sector hp h.proj.isIdempotentElem.eq (h.solve_rev a) (h.support_rev a) hc
  exact ((ha.mul hg).mul ha).mul ((Preserves.one M).add
    ((hg.mul ((Preserves.one M).add he)).scale 2))

theorem star_metric (h : StarSystem P T A E G)
    (ht : Preserves M T) (ha : Preserves M A) : Preserves M (metric T E) := by
  have hs := ((((ha.mul ht).mul ha).sub ht).scale (2⁻¹))
  rw [h.defect,add_sub_cancel_left,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hs
  exact ((Preserves.one M).add ht).add hs

end Defect.Spokes
end Kitaev
