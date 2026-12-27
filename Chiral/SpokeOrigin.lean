module

public import Chiral.SpokeEndpoint

/-!
# The transverse complement anticommutes with both physical tips
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Grid Wick Majorana Bath
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

def tip (a : Axis) (s : Bool) (k : Cell L) : ℂ := if s then armVector a k else 1

theorem origin_car (hu : Legs U) (hf : Silent i f) (a : Axis) (s : Bool) (k : Cell L) :
    anti (star (create U f i 2 k)) (endpoint U f i a s) =
      if amplitude k ≠ 0 then ((L:ℂ)⁻¹ * tip a s k) • (1:Op d) else 0 := by
  by_cases hk : amplitude k = 0
  · simp [hk,create,anti]
  rw [ite_eq_left hk,← create_base U f i a,create_endpoint hu hf a s ((nonzero_base a k).mpr hk)]
  rfl

theorem make_endpoint (hu : Legs U) (hf : Silent i f) (a : Axis) (s : Bool)
    (w : Cell L → ℂ) :
    anti (star (make (create U f i 2) w)) (endpoint U f i a s) =
      pairing w (tip a s) • (1:Op d) := by
  have he (x : Cell L → Op d) (z : Op d) :
      anti (∑ k, x k) z = ∑ k, anti (x k) z := by
    simp only [anti,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
  rw [make,star_smul,star_inv₀,star_natCast,star_sum,anti_scale,he,pairing,div_eq_inv_mul,
    sq,_root_.mul_inv_rev,mul_smul,mul_smul,Finset.sum_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [star_smul,anti_scale,origin_car hu hf]
  split
  · rw [smul_smul,smul_smul,mul_left_comm]
  · simp

theorem spare_tip (L : ℕ) [NeZero L] (p : ℝ → ℝ) (s : Bool) (hab : a ≠ b) :
    pairing (L := L) (spare a b p) (tip a s) = 0 := by
  cases s
  · rw [show tip (L := L) a false = wavelet a false 1 by funext k; simp [tip,wavelet,ray]]
    exact spare_perp L p 1 false hab
  have he : pairing (L := L) (spare a b p) (tip a true) =
      pairing (L := L) (spare a b p) (wavelet a true 1) +
        pairing (L := L) (spare a b p) (wavelet a false id) := by
    rw [pairing,pairing,pairing,← add_div,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split
    · simp only [tip,ite_true,wavelet,ray,Pi.one_apply,Complex.ofReal_one,id,
        Bool.false_eq_true,ite_false]
      ring
    · rw [add_zero]
  rw [he,spare_perp _ _ _ _ hab,spare_perp _ _ _ _ hab,add_zero]

theorem spare_endpoint (hu : Legs U) (hf : Silent i f) (hab : a ≠ b)
    (s : Bool) (p : ℝ → ℝ) :
    anti (star (make (create U f i 2) (spare a b p))) (endpoint U f i a s) = 0 := by
  rw [make_endpoint hu hf,spare_tip _ _ _ hab,zero_smul]

end Defect.Spokes
end Kitaev
