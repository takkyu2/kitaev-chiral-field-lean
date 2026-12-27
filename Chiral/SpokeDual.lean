module

public import Chiral.SpokeExpansion

/-!
# An exact two-source adjoint identity for an oriented pair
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

variable {z y j k δ F V W : Op d} {u w b c s t : ℝ}

def testValue (R z F V W j k : Op d) :=
  2*gram R 1 z F - 2*Wick.scalar R z + 2*gram R 1 V j + 2*gram R 1 W k

def firstDefect (F H j : Op d) := (2:ℝ) • F - 1 - H*j
def nextDefect (A H j k : Op d) := (4:ℝ) • (A*j) - H*k

theorem adjoint (h : star H = H) (R X Y : Op d) :
    gram R 1 X (H*Y) = gram R 1 (H*X) Y := by
  rw [gram,gram,mul_one,mul_one,star_mul,h,mul_assoc]

theorem dual_identity (ha : star A = A) (hh : star H = H)
    (hv : H*(X-z) = V + (4:ℝ) • (A*δ)) (hw : H*δ = W)
    (hz : gram R B z y = gram R 1 z F) (hx : gram R B (X-z) y = gram R 1 (X-z) F)
    (j k : Op d) :
    firstVariation R B X z y - testValue R z F V W j k =
      2*gram R 1 (X-z) (firstDefect F H j) + 2*gram R 1 δ (nextDefect A H j k) := by
  rw [firstVariation,hz,hx,testValue,firstDefect,nextDefect]
  simp only [gram_sub',gram_real',adjoint hh,adjoint ha,hv,hw,gram_add,gram_real]
  ring

theorem dual_estimate (hr : State R) (ha : star A = A) (hh : star H = H)
    (hv : H*(X-z) = V + (4:ℝ) • (A*δ)) (hw : H*δ = W)
    (hz : gram R B z y = gram R 1 z F) (hx : gram R B (X-z) y = gram R 1 (X-z) F)
    (hu : 0 ≤ u) (hw' : 0 ≤ w) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : gram R 1 (X-z) (X-z) ≤ u^2) (hd' : gram R 1 δ δ ≤ w^2)
    (hj : gram R 1 (firstDefect F H j) (firstDefect F H j) ≤ b^2)
    (hk : gram R 1 (nextDefect A H j k) (nextDefect A H j k) ≤ c^2) :
    |firstVariation R B X z y - testValue R z F V W j k| ≤ 2*(u*b+w*c) := by
  have h₁ := gram_abs hr zero_le_one hd hj hu hb
  have h₂ := gram_abs hr zero_le_one hd' hk hw' hc
  rw [dual_identity ha hh hv hw hz hx,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

end Defect.Spokes
end Kitaev
