module

public import Chiral.Envelope

/-!
# Retaining the exterior of a truncated interaction
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q : Cell L} {s r m n j : ℕ}
variable {X Y : Obs L} {u v w a b c : ℝ}

variable {D : ℕ}

theorem lose_power (hv : 0 < v) (hu : 0 < u) (hz : u*v ≤ w) (hw : v ≤ w)
    (ha : 0 ≤ a) (hh : a*w^(n+D) ≤ b*v^(n+D)) :
    a*w^n ≤ (b/u^D)*v^n := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (u*v)^D)
  have hw' : 0 < w := hv.trans_le hw
  rw [mul_pow,show b/u^D * v^n * (u^D*v^D) = b*v^(n+D) by rw [pow_add]; field_simp]
  rw [← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz _) (by positivity)).trans
    (by rwa [mul_assoc,← pow_add])

theorem shed (h : Envelope p (n+D) X a v) (hv : 0 < v) (hu : 1 ≤ u)
    (hs : u*v ≤ (s:ℝ)+1) (hs' : (s:ℝ) ≤ w) (hw : v ≤ w) :
    Envelope p n (loss (p,false) s X) (2*(a/u^D)) w := by
  have hu' : 0 < u := by linarith
  have hw' : 0 < w := hv.trans_le hw
  have ha := h.nn
  have hz := (le_mul_of_one_le_left hv.le hu).trans hs
  have he : ‖loss (p,false) s X‖ ≤ a/u^D := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < v^n)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hz _) (norm_nonneg _)).trans
      (lose_power hv hu' hs hz (norm_nonneg _) (h.tail _))
  refine ⟨by linarith [norm_nonneg (loss (p,false) s X)],fun r => ?_⟩
  rcases le_or_gt s r with hr|hr
  · have hk : loss (p,false) r (Propagation.cut (p,false) s X) = 0 :=
      sub_eq_zero.mpr ((cut_spec _ _ _).2.1 (widen (cut_spec _ _ _).1 hr)).symm
    change ‖loss (p,false) r (X - Propagation.cut (p,false) s X)‖ * _ ≤ _
    rw [map_sub,hk,sub_zero]
    have ht : (s:ℝ)+1 ≤ r+1 := by gcongr
    apply (lose_power hv hu' (hs.trans ht) (hz.trans ht) (norm_nonneg _) (h.tail r)).trans
    gcongr
    · linarith [show 0 ≤ a/u^D by positivity]
  have ht : (r:ℝ)+1 ≤ w := (show (r:ℝ)+1 ≤ s by exact_mod_cast hr).trans hs'
  apply (mul_le_mul_of_nonneg_right (loss_le _ _ _) (by positivity)).trans
  gcongr

theorem cut_herm (h : star X = X) (p : Cell L) (s : ℕ) :
    star (Propagation.cut (p,false) s X) = Propagation.cut (p,false) s X := by rw [← (cut_spec _ _ _).2.2.2,h]

end Scale
end Kitaev
