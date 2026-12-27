module

public import Chiral.UniformFilter
public import Chiral.BracketCost

/-!
# Transport of the full weighted norm at bounded speed
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

variable {J K : Obs L} {a₀ b₀ t t' δ : ℝ}

def flowBill (n : ℕ) : ℝ :=
  1 + 2*8^n + 2*totalBill*poly n + 2*(Propagation.front patchV)^n

theorem flowBill_one (n : ℕ) : 1 ≤ flowBill n := by
  have h := bill_nonneg
  have h' := poly_pos n
  have he := patchV_nn
  unfold flowBill Propagation.front
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact le_add_of_nonneg_right (by positivity)

theorem evolve_isometry (hh : H.IsHermitian) (t : ℝ) (X Y : Obs L) :
    ‖evolve H t X-evolve H t Y‖ = ‖X-Y‖ := by
  have he : evolve H t X-evolve H t Y = evolve H t (X-Y) := by
    simp only [evolve,Frequency.flow,mul_sub,sub_mul]
  rw [he,evolve_norm hh]

theorem flow_env (hh : H.IsHermitian) (hs : Speed H 1 patchV) (hx : Envelope p n X d 1)
    (t : ℝ) : Envelope p n (evolve H t X) (flowBill n*d*(1+|t|^n)) 1 := by
  have hd := hx.nn
  have hg := flowBill_one n
  have hb := bill_nonneg
  have hp := poly_pos n
  have hf : 0 ≤ Propagation.front patchV := by
    have := patchV_nn
    unfold Propagation.front; positivity
  refine ⟨?_,fun r => ?_⟩
  · rw [evolve_norm hh]
    apply (hx.norm.trans (le_mul_of_one_le_left hd hg)).trans
    exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hg) hd)
      (le_add_of_nonneg_right (by positivity))
  let i : Site L := (p,false)
  let s := r/8
  let Y := Propagation.cut i s X
  have hy := cut_spec i s X
  have he : (r:ℝ)+1 ≤ 8*((s:ℝ)+1) := by
    exact_mod_cast (show r+1 ≤ 8*(s+1) by unfold s; omega)
  have hu : ‖loss i r (evolve H t X)‖ ≤
      2*‖loss i s X‖ + ‖loss i r (evolve H t Y)‖ := by
    apply (norm_le_norm_sub_add _ _).trans
    rw [← map_sub]
    exact add_le_add_left ((loss_le _ _ _).trans_eq (by rw [evolve_isometry hh]; rfl)) _
  have h₁ : 2*‖loss i s X‖*((r:ℝ)+1)^n ≤ 2*8^n*d := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n) (by positivity)).trans
    rw [mul_pow]
    have h := hx.tail s
    rw [one_pow,mul_one] at h
    change ‖loss i s X‖ * _ ≤ _ at h
    linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2*8^n by positivity)]
  have h₂ := dynamic_loss hh hs hy.1 (show 8*s ≤ r+1 by unfold s; omega) n t
  have hv : ‖Y‖ ≤ d := hy.2.2.1.trans hx.norm
  have h₃ : ‖loss i r (evolve H t Y)‖*((r:ℝ)+1)^n ≤
      2*totalBill*poly n*d + 2*(Propagation.front patchV)^n*d*|t|^n := by
    apply (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
    change (early n r ‖Y‖ + late n r patchV ‖Y‖ * |t|^n) * _ ≤ _
    rw [add_mul,mul_right_comm (late _ _ _ _),early,late,div_mul_cancel₀ _ (by positivity),
      div_mul_cancel₀ _ (by positivity)]
    apply le_trans _ (show 2*d*totalBill*poly n + 2*d*(Propagation.front patchV)^n*|t|^n =
      2*totalBill*poly n*d+2*(Propagation.front patchV)^n*d*|t|^n by ring).le
    gcongr
  rw [one_pow,mul_one]
  apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
  rw [add_mul]
  apply (add_le_add h₁ h₃).trans
  rw [mul_add,mul_one,← add_assoc]
  apply add_le_add
  · unfold flowBill
    linarith only [hd,show 0 ≤ 2*(Propagation.front patchV)^n*d by positivity]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hd

end PlaneSpin
end Kitaev
