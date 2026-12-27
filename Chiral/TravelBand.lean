module

public import Chiral.InnerSoft

/-!
# Spatial estimates for the localized rotations and the complementary global rotations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {s r l m j w k : ℕ}
variable {A B E F : Op (Pin L)} {a b t : ℝ}

theorem Travel.widen (h : Travel p r w a A B) {v : ℕ} (hv : w ≤ v) :
    Travel p r v a A B := by
  refine ⟨h.nn,h.src,h.dst,fun j hj => h.near _ (by omega),?_⟩
  intro j hj
  have hh := (contract_right (Swap.proj_norm (pad_proj p (j+v)).one_sub) _).trans
    (h.far j (by omega))
  rwa [mul_assoc _ (1-pad p (j+w)),sub_mul,one_mul,mul_sub (pad p (j+w)),
    mul_one,pad_order p (by omega : j+w ≤ j+v),sub_self,sub_zero] at hh

theorem Travel.sandwich (h : Travel p r w a A A) (q : Travel p r w a E E) :
    Travel p r (w+w) (10*a) (A*pad p r*E) (A*1*E) := by
  have ht := (h.mul (Travel.cut p r)).mul q
  rw [Nat.add_zero] at ht
  exact ht.mono (by linarith)

structure PolarTravel (p : Cell L) (r w : ℕ) (a : ℝ) (B : Op (Pin L)) : Prop where
  herm : star B = B
  rem : 0 ≤ soft B
  upper : soft B ≤ 1
  pos : Travel p r w a B B
  neg : Travel p r w a Bᵀ Bᵀ

namespace PolarTravel

theorem upper_path (h : PolarTravel p r w a B) :
    Travel p r (4*w) (20*a) (hard B (pad p r)) (hard B 1) := by
  have hd := pad_proj p r
  have he := (h.pos.sandwich h.pos).plus (h.neg.sandwich h.neg)
    (hard_norm h.herm h.rem hd.nonneg (proj_le hd))
    (hard_norm h.herm h.rem zero_le_one le_rfl)
  exact (he.widen (by omega : w+w ≤ 4*w)).mono (by linarith)

theorem lower_self (h : PolarTravel p r w a B) :
    Travel p r (w+w) (8*a) (soft B) (soft B) := by
  have hc := contraction h.rem h.upper
  have hh := hard_norm h.herm h.rem zero_le_one le_rfl
  rw [hard,mul_one,mul_one] at hh
  rw [soft,sub_eq_add_neg,hard,mul_one,mul_one] at hc ⊢
  exact ((Travel.identity p r _).plus
    ((h.pos.mul h.pos).plus (h.neg.mul h.neg) hh hh).neg hc hc).mono (by linarith)

theorem lower_path (h : PolarTravel p r w a B) (q : PolarTravel p r w a F)
    (hv : soft F * soft B = soft B) :
    Travel p r (4*w) (80*a) (blend (soft B) (soft F) (pad p r)) (soft B) := by
  have he := (h.lower_self.sandwich q.lower_self).avg (q.lower_self.sandwich h.lower_self)
  rw [← show blend (soft B) (soft F) 1 =
    avg (soft B * 1 * soft F) (soft F * 1 * soft B) from rfl,
    blend_full (soft_star h.herm) (soft_star q.herm) hv] at he
  exact (he.widen (by omega : w+w+(w+w) ≤ 4*w)).mono (by linarith)

end PolarTravel

end Shell
end Kitaev
