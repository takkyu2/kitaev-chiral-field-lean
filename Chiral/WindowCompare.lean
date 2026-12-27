module

public import Chiral.PolyTail
public import Chiral.PolyChart
public import Chiral.SweepResidual

/-!
# Functional calculus on a window with no assumptions on distant rows
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {r s m : ℕ} {A B : Op (Pin L)}
variable {ε : ℝ} {f : ℝ → ℝ}

theorem window_error (c : Chart A) (ha : ‖A‖ ≤ 10) (h : Agree p r 2 A B)
    (hs : s+2*m ≤ r) (he : 0 ≤ ε) (hf : Approx m f ε) :
    ‖pad p s * c.eval f * (1-pad p r)‖ ≤ ε := by
  obtain ⟨a,hf⟩ := hf
  have hh := contract_left (Swap.proj_norm (pad_proj p s)) (c.eval f - polyOp a m A)
  have ht := (contract_right (Swap.proj_norm (pad_proj p r).one_sub) _).trans
    (hh.trans (c.poly_error ha he hf))
  rwa [mul_sub (pad p s),sub_mul,row_stop (poly_agree h a m) hs,sub_zero] at ht

theorem window_tail (c : Chart A) (ha : ‖A‖ ≤ 10) (h : Agree p r 2 A B)
    (hs : s+2*m ≤ r) (he : 0 ≤ ε) (hf : Approx m f ε) :
    ‖(1-pad p r)*c.eval f*pad p s‖ ≤ ε := by
  rw [← norm_star,star_mul,star_mul,(pad_proj _ _).isSelfAdjoint.star_eq,
    (pad_proj _ _).one_sub.isSelfAdjoint.star_eq,c.star_eval,← mul_assoc]
  exact window_error c ha h hs he hf

theorem window_compare (c : Chart A) (d : Chart B) (ha : ‖A‖ ≤ 10) (hb : ‖B‖ ≤ 10)
    (h : Agree p r 2 A B) (hs : s+2*m ≤ r) (he : 0 ≤ ε) (hf : Approx m f ε) :
    ‖pad p s * (c.eval f - d.eval f)‖ ≤ 2*ε := by
  obtain ⟨a,hf⟩ := hf
  have hc := (contract_left (Swap.proj_norm (pad_proj p s)) _).trans (c.poly_error ha he hf)
  have hd := (contract_left (Swap.proj_norm (pad_proj p s)) _).trans (d.poly_error hb he hf)
  rw [mul_sub,row_equal (poly_agree h a m) hs] at hc
  rw [mul_sub,norm_sub_rev] at hd
  rw [two_mul,mul_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hc hd)

theorem compare_columns (c : Chart A) (d : Chart B) (ha : ‖A‖ ≤ 10) (hb : ‖B‖ ≤ 10)
    (h : Agree p r 2 A B) (hs : s+2*m ≤ r) (he : 0 ≤ ε) (hf : Approx m f ε) :
    ‖(c.eval f - d.eval f)*pad p s‖ ≤ 2*ε := by
  rw [← norm_star,star_mul,(pad_proj _ _).isSelfAdjoint.star_eq,
    star_sub,c.star_eval,d.star_eval]
  exact window_compare c d ha hb h hs he hf

end Shell
end Kitaev
