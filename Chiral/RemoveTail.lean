module

public import Chiral.SpinCut

/-!
# Absorbing the last scalar error through exact annihilation of a low-energy subspace
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H K X Y R Z : Op d} {a b t w : ℝ} {n i : ℕ}

variable {A P : Op d} {e : ℝ}

theorem restricted_le (hp : IsStarProjection P) (ha : 0 ≤ A) (hc : Commute A P) :
    A * P ≤ A := by
  have he := dress_nonneg (1-P) ha
  rw [dress,hp.one_sub.isSelfAdjoint.star_eq,restrict_eq hp.one_sub
    ((Commute.one_right _).sub_right hc),mul_sub,mul_one] at he
  exact sub_nonneg.mp he

theorem restricted_bound (hp : IsStarProjection P) (ha : 0 ≤ A) (hc : Commute A P)
    (hx : X.IsHermitian) (hv : X*P = X) (hn : 0 ≤ a) (hr : e • P ≤ A*P)
    (hb : b ≤ a*e) (h : X ≤ a • A + b • (1:Op d)) :
    X ≤ (2*a) • A := by
  have ht := congrArg star hv
  rw [star_mul,hp.isSelfAdjoint.star_eq,hx.star_eq] at ht
  have hh := compress_mono h (isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint)
  rw [ht,hv,mul_add,add_mul,compress_scalar hp,Matrix.mul_smul,Matrix.smul_mul,restrict_eq hp hc] at hh
  have he : b • P ≤ a • (A*P) := by
    apply (smul_le_smul_of_nonneg_right hb hp.nonneg).trans
    rw [mul_smul]
    exact smul_le_smul_of_nonneg_left hr hn
  rw [two_mul,add_smul]
  exact (hh.trans (add_le_add le_rfl he)).trans (add_le_add
    (smul_le_smul_of_nonneg_left (restricted_le hp ha hc) hn)
    (smul_le_smul_of_nonneg_left (restricted_le hp ha hc) hn))

theorem remove_tail (hh : H.IsHermitian) (hx : X.IsHermitian) (hn : 0 ≤ a)
    (hv : Kills H (E H 1+e) X) (hb : b+a*(E H 1-t) ≤ a*e)
    (h : Bounds X (a • (H-t • (1:Op d))+b • (1:Op d))) :
    Bounds X ((2*a) • aboveFirst H) := by
  let c := chart hh.star_eq
  have hp := beyond_proj c (E H 1+e)
  have hc : Commute (aboveFirst H) (beyond c (E H 1+e)) :=
    (beyond_comm c _).sub_left ((Commute.one_left _).smul_left _)
  have hu := beyond_cost hh c (le_refl (E H 1+e))
  have he : a • (H-t • (1:Op d))+b • (1:Op d) =
      a • aboveFirst H + (b+a*(E H 1-t)) • (1:Op d) := by
    rw [aboveFirst,smul_sub,smul_sub,add_smul,mul_smul,sub_smul,smul_sub]
    abel
  rw [he] at h
  have hr := beyond_eq hv c
  exact ⟨restricted_bound hp (first_lower hh) hc hx hr hn hu hb h.1,
    restricted_bound hp (first_lower hh) hc hx.neg (by rw [neg_mul,hr]) hn hu hb h.2⟩

end Shell
end Kitaev
