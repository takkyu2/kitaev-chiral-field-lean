module

public import Chiral.CleanCancel
public import Chiral.Layers
public import Chiral.DoubleCut

/-!
# From single-sector column bounds to a norm bound on all undetected states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {a : ℝ}

theorem square_bound [Nonempty d] {A : Op d} (ha : 0 ≤ a) :
    ‖A‖ ≤ a ↔ star A * A ≤ a^2 • (1 : Op d) := by
  rw [← sq_le_sq₀ (norm_nonneg A) ha,sq,← CStarRing.norm_star_mul_self,
    CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _),
    Algebra.algebraMap_eq_smul_one]

theorem bound_sector [Nonempty d] {X Y : Op d} (hp : IsStarProjection Y) (hh : X*Y = X)
    (hv : ‖X‖ ≤ a) : star X * X ≤ a^2 • Y := by
  have he := compress_mono ((square_bound ((norm_nonneg _).trans hv)).mp hv)
    (isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint)
  have ht := congrArg star hh
  rw [star_mul,hp.isSelfAdjoint.star_eq] at ht
  rwa [← mul_assoc Y,ht,mul_assoc,hh,compress_scalar hp] at he

variable {L : ℕ} [NeZero L] {p : Cell L} {r s : ℕ} {X : Obs L}
variable {A : Gauge L → Op (Pin L)} {P : Gauge L → Obs L}

theorem sum_columns (hL : 2 ≤ L) (hl : Even L) (hr : r+2 ≤ s) (hs : r < L/2)
    (hp : ∀ g, SliceTest g p s (A g) (P g))
    (hx : Local (p,false) r X) (hh : star X = X)
    (ha : 0 ≤ a) (hv : ∀ g, P g ≠ 0 → ‖X * P g‖ ≤ a) :
    ‖X * ∑ g, P g‖ ≤ a := by
  have hsep (g k : Gauge L) (hne : g ≠ k) : star (X * P g) * (X * P k) = 0 := by
    by_cases hg : clear p s g
    · by_cases hk : clear p s k
      · have he := clean_cancel hL hl (hx.mul hx) hr hs hg hk hne
        rw [star_mul,(hp g).proj.isSelfAdjoint.star_eq,hh,← (hp g).right,← (hp k).left]
        have he' := congrArg (fun B => P g * B * P k) he
        simpa only [mul_assoc,mul_zero,zero_mul] using he'
      rw [(hp k).clean hk,mul_zero,mul_zero]
    rw [(hp g).clean hg,mul_zero,star_zero,zero_mul]
  rw [square_bound ha,Finset.mul_sum,star_sum,Finset.sum_mul]
  have ht : a^2 • (1:Obs L) = ∑ g : Gauge L, a^2 • sector g := by
    rw [← Finset.smul_sum,show ∑ g : Gauge L, sector g = 1 from (loop_checks _).joint_sum]
  rw [ht]
  apply Finset.sum_le_sum
  intro g _
  rw [Finset.mul_sum,Finset.sum_eq_single g]
  · apply bound_sector (sector_proj g) (by rw [mul_assoc,(hp g).right])
    by_cases hg : P g = 0
    · simpa [hg] using ha
    exact hv g hg
  · exact fun k _ hk => hsep g k hk.symm
  simp

end Shell
end Kitaev
