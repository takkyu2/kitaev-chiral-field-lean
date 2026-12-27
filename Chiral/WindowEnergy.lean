module

public import Chiral.MixJets
public import Chiral.SwitchEnergy
public import Chiral.MomentFlow

/-!
# Arbitrarily high moments after the soft rotation and exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
variable {L : ℕ} [NeZero L] {r : ℕ} {p : Cell L}
variable {A B G : Op (Pin L)} {C D : Pin L → Op d} {a t u : ℝ} {c : Chart G}

def bandwidth (r : ℕ) (u : ℝ) := (1+2*area r*(amplitude u)^2)*(16*u)

theorem bandwidth_ge (r : ℕ) {u : ℝ} (hu : 0 ≤ u) : 16*u ≤ bandwidth r u := by
  apply le_mul_of_one_le_left (by positivity)
  unfold area; exact le_add_of_nonneg_right (by positivity)

theorem bandwidth_pos (r : ℕ) {u : ℝ} (hu : 0 < u) : 0 < bandwidth r u :=
  lt_of_lt_of_le (by positivity) (bandwidth_ge _ hu.le)

omit [Nonempty d] in
theorem blend_skew (h : Pair C D) (hb : star A = A) (hf : star B = B)
    (p : Cell L) (r : ℕ) :
    star (mix C D (softCore A B p r)) = -mix C D (softCore A B p r) :=
  mix_star h (blend_star (soft_star hb) (soft_star hf) (pad_proj _ _).isSelfAdjoint.star_eq)
    (blend_symm (soft_symm _) (soft_symm _) (pad_symm _ _))

theorem window_energy {R : Op d} (h : Pair C D) (hg : Gᵀ = -G) (hu : 0 < u)
    (hb : star A = A) (hf : star B = B) (hA : SmallRows c (soft A) u (amplitude u))
    (hB : SmallRows c (soft B) u (amplitude u))
    (he : raised D G t * R = 0) (hr : ‖R‖ ≤ 1) (p : Cell L) (r m : ℕ) :
    Moments (raised C G t) (rotated C D A B p r R) m (momentFactor m) (bandwidth r u) := by
  have hh := blend_jets h hg hu (by unfold amplitude; positivity : 0 ≤ amplitude u)
    (soft_symm _) (soft_symm _) hA hB p r t
  have hx : 2*area r*amplitude u^2*(16*u) ≤ bandwidth r u :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hv := hh.price (by unfold area; positivity) (by positivity) hx (bandwidth_ge r hu.le)
  exact quarter_moments h (vacuum_moments (blend_skew h hb hf p r)
    (bandwidth_pos r hu).le hv he hr m (by positivity) (by linarith [Real.pi_lt_four]))

end Shell
end Kitaev
