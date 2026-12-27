module

public import Chiral.FormLevels

/-!
# Accumulation of the energy and subspace errors in the moving frame
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {i j k n : ℕ}
variable {H K D A X Y P Q R U V : Op d} {F G : Frame d}
variable {a b c e f g m r s t u v w ε : ℝ}

structure Tracked (H K U : Op d) (a b c ε t : ℝ) : Prop where
  unit : U ∈ unitary (Op d)
  basis : ‖low3 K-dress U (low3 H)‖ ≤ ε*t
  control : Control H (dress (star U) K-H) (a+t*b) (t*(2*c))

theorem Tracked.close (h : Tracked H K U a b c ε t) (he : 0 ≤ ε) (ht : t ≤ 1) :
    ‖low3 H-dress (star U) (low3 K)‖ ≤ ε := by
  rw [norm_sub_rev,← norm_dress h.unit,dress_sub,dress_cancel h.unit]
  exact h.basis.trans (mul_le_of_le_one_right he ht)

theorem Tracked.advance {J : Op d} (h : Tracked H K U a b c ε t) (hu : 0 ≤ u)
    (hj : J ∈ unitary (Op d)) (ha : A.IsHermitian) (hk : K.IsHermitian) (hx : X.IsHermitian)
    (hp : ‖low3 A-dress J (low3 K)‖ ≤ ε*u)
    (hv : ‖dress (star J) A-K-u • X‖ ≤ c*u)
    (hc : Control H (dress (star U) X) b c) :
    Tracked H A (J*U) a b c ε (t+u) := by
  refine ⟨Submonoid.mul_mem _ hj h.unit,?_,?_⟩
  · rw [show dress (J*U) (low3 H) = dress J (dress U (low3 H)) by simp only [dress,star_mul,mul_assoc]]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (dress J (low3 K)) _).trans
    rw [← dress_sub,norm_dress hj,mul_add,add_comm (ε*t)]
    exact add_le_add hp h.basis
  let Z := dress (star J) A-K-u • X
  have hz : Z.IsHermitian := ((dress_herm _ ha).sub hk).sub (hx.smul (star_trivial u))
  have hn : ‖dress (star U) Z‖ ≤ c*u := (norm_dress (star_unit h.unit) Z).trans_le hv
  have hw := (h.control.add (hc.scale hu)).add (Control.error H (dress_herm _ hz) hn)
  rw [add_zero,show a+t*b+u*b = a+(t+u)*b by ring,show t*(2*c)+u*c+c*u = (t+u)*(2*c) by ring] at hw
  convert hw using 1
  rw [star_mul,show dress (star U * star J) A =
    dress (star U) (dress (star J) A) by simp only [dress,star_mul,mul_assoc]]
  dsimp [Z]
  rw [dress_sub,dress_sub,dress_smul]
  abel

theorem Tracked.clear (h : Tracked H K U a b c ε t) (hh : Clear H g) (hk : K.IsHermitian)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : a+b ≤ 1/8) (hg : 2*c ≤ g)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 2*g ≤ spacing K :=
  hh.lower_dress hk h.unit h.control (by positivity)
    ((add_le_add_right (mul_le_of_le_one_left hb ht') a).trans hu)
    ((mul_le_of_le_one_left (by positivity) ht').trans hg)

end FinalStep
end Kitaev
