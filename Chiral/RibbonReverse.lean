module

public import Chiral.RibbonPolar
public import Chiral.RibbonEnergy

/-!
# Recovery of the off-diagonal matrix element from the low-band weight
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}
variable {u t : Ket d} {z : ℂ}
variable {H : Op d} {F : Frame d} {w₀ M g η : ℝ}

theorem weight_entry (u v : Ket d) :
    (inner ℂ v (act (pure u) v)).re = ‖inner ℂ u v‖^2 := by
  rw [act_pure,inner_smul_right,← inner_conj_symm v u,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem pair_weight (hp : IsStarProjection P) (hs : P = pure u + pure v + pure w)
    (he : act (star X) w = 0) :
    ‖act P (act X v)‖^2 = ‖inner ℂ u (act X v)‖^2 + ‖inner ℂ v (act X v)‖^2 := by
  have ht : inner ℂ w (act X v) = 0 := by
    rw [← star_star X,← act_adj,he,inner_zero_left]
  have hj : (inner ℂ (act X v) (act P (act X v))).re = ‖act P (act X v)‖^2 := by
    rw [← pure_expect _ _ hp,pure_inner,act_mul,act_mul,← act_adj]
  rw [← hj,hs,act_add,act_add,inner_add_right,inner_add_right,Complex.add_re,
    Complex.add_re,weight_entry,weight_entry,weight_entry,ht,norm_zero]
  ring

theorem entry_small (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖X‖ ≤ 1) :
    ‖inner ℂ u (act X v)‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans (by rw [hu,one_mul]; exact (act_small hx v).trans hv.le)

theorem diag_weight (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℂ u v = 0)
    (hx : ‖X‖ ≤ 1) (h : ‖act X u-v‖ ≤ η)
    (h1 : ‖mean (pure v) X - mean (pure u) X‖ ≤ η*‖X‖) :
    ‖inner ℂ v (act X v)‖^2 ≤ 2*η := by
  have hn := (norm_nonneg _).trans h
  have hh := (norm_inner_le_norm (𝕜 := ℂ) u (act X u-v)).trans (by rwa [hu,one_mul] : _ ≤ η)
  rw [inner_sub_right,ho,sub_zero] at hh
  rw [pure_inner,pure_inner] at h1
  have h2 := norm_le_norm_sub_add (inner ℂ v (act X v)) (inner ℂ u (act X u))
  have h3 := entry_small hv hv hx
  nlinarith only [hh,h1,h2,h3,mul_le_of_le_one_right hn hx,norm_nonneg (inner ℂ v (act X v))]

theorem weight_large (hv : ‖v‖ = 1) (hx : ‖X‖ ≤ 1) (h : ‖act X u-v‖ ≤ η)
    (h2 : ‖mean (pure v) (star X*X) - mean (pure u) (star X*X)‖ ≤ η*‖star X*X‖) :
    1-3*η ≤ ‖act X v‖^2 := by
  have hn := (norm_nonneg _).trans h
  have hh := (norm_sub_norm_le v (act X u)).trans ((norm_sub_rev _ _).le.trans h)
  rw [hv] at hh
  have ht : ‖star X*X‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hx
  rw [norm_sub_rev] at h2
  have he := (Complex.re_le_norm _).trans (h2.trans (mul_le_of_le_one_right hn ht))
  rw [Complex.sub_re,act_sq,act_sq] at he
  nlinarith only [he,hh,sq_nonneg (1-‖act X u‖)]

theorem reverse_bound (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℂ u v = 0)
    (hp : IsStarProjection P) (hs : P = pure u + pure v + pure w) (he : act (star X) w = 0)
    (hx : ‖X‖ ≤ 1) (h : ‖act X u-v‖ ≤ η)
    (h1 : ‖mean (pure v) X - mean (pure u) X‖ ≤ η*‖X‖)
    (h2 : ‖mean (pure v) (star X*X) - mean (pure u) (star X*X)‖ ≤ η*‖star X*X‖)
    (h3 : ‖act X v‖^2 - ‖act P (act X v)‖^2 ≤ δ) :
    1-(5*η+δ) ≤ ‖inner ℂ u (act X v)‖ := by
  rw [pair_weight hp hs he] at h3
  have hle := entry_small hu hv hx
  nlinarith only [h3,diag_weight hu hv ho hx h h1,weight_large hv hx h h2,
    hle,norm_nonneg (inner ℂ u (act X v))]

end Ribbon
end Kitaev
