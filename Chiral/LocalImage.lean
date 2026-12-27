module

public import Chiral.SpreadMap

/-!
# A uniform quasi-local approximation at every center and every fixed moment
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}

def decay (f : ℕ → ℝ) (n : ℕ) :=
  4 * 2^(n+4+4) * Real.exp (f (n+4+4)) * powerBill

theorem decay_nn (f : ℕ → ℝ) (n : ℕ) : 0 ≤ decay f n :=
  mul_nonneg (by positivity) powerBill_nn

theorem Control.local_image (hu : U ∈ unitary (Obs L)) (hs : Spreads U f t)
    (hf : ∀ n, 0 ≤ f n) (ht : t ≤ 1) : LocalMap U (decay f) := by
  intro i s k n X hx
  let Y := dress U X
  have hy := cut_spec (i.1,false) (s+k) Y
  refine ⟨_,hy.1,hy.2.2.1.trans_eq (norm_dress hu X),?_⟩
  have hx' : Local (i.1,false) s X := hx
  have hw := hs (Watches.ball hx' 1 (n+4+4))
  have he := hw.tail (n := n+4) (by decide) (Nat.le_add_right s k)
  have hp := powerBill_nn
  have hb := Real.exp_le_exp.mpr (mul_le_of_le_one_right (hf (n+4+4)) ht)
  have hi : (((s+k:ℕ):ℝ)+1)^4 ≤ (((s:ℝ)+1)*((k:ℝ)+1))^4 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) k)]
  have ht' : Scale.width s (s+k) = (k:ℝ)+1 := by simp [Scale.width]
  change ‖loss (i.1,false) (s+k) Y‖ * ((k:ℝ)+1)^n ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((k:ℝ)+1)^4)
  rw [mul_assoc (‖loss (i.1,false) (s+k) Y‖),← pow_add]
  rw [ht',Nat.cast_one,mul_one] at he
  apply he.trans
  calc
    _ ≤ 2*(2*‖X‖*2^(n+4+4)*Real.exp (f (n+4+4))) *
        (((s:ℝ)+1)*((k:ℝ)+1))^4 * powerBill := by gcongr
    _ = _ := by unfold decay; ring

theorem Control.both (h : Control U f b t) (hf : ∀ n, 0 ≤ f n) (ht : t ≤ 1) :
    LocalMap U (decay f) ∧ LocalMap (star U) (decay f) :=
  ⟨local_image h.unit h.forward hf ht,local_image (star_unit h.unit) h.reverse hf ht⟩

end Continuation
end Kitaev
