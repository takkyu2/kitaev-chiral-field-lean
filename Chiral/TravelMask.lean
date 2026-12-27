module

public import Chiral.TravelBand
public import Chiral.MaskCapture

/-!
# Simultaneous localization of the two frequency signs
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

open Bloch
variable {L : ℕ} [NeZero L] {p : Cell L} {s r m w n : ℕ}
variable {x y κ C t a : ℝ} {A : Op (Pin L)} {f : ℝ → ℝ}

theorem Approx.reverse (h : Approx m f a) : Approx m (fun u => f (-u)) a := by
  obtain ⟨b,hb⟩ := h
  refine ⟨fun j => b j * (-1:ℂ)^j,fun z hz => ?_⟩
  have hu := hb (-z) (by rwa [abs_neg])
  have he : polyAt b m (-z) = polyAt (fun j => b j * (-1:ℂ)^j) m z := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_neg,← neg_one_mul (z:ℂ),mul_pow,mul_assoc]
  rwa [he] at hu

theorem travel_func (c : Chart A) (ha : ‖A‖ ≤ 10) (h : Agree p r 2 A A)
    (hu : ∀ z, |f z| ≤ 1) (hb : 0 ≤ a) (hf : Approx m f a) :
    Travel p r (2*m) a (c.eval f) (c.eval f) := by
  refine ⟨hb,c.eval_le_one hu,c.eval_le_one hu,by simp [hb],fun l _ => ?_⟩
  exact window_error c ha (show Agree p (l+2*m) 2 A A from
    ⟨h.spread,fun _ _ _ => rfl⟩) le_rfl hb hf

theorem MaskCost.mask_travel (h : MaskCost n C) (hL : 2 ≤ L) (hx : Near x) (hy : Near y)
    (hk : |κ| ≤ 1) (hm : 0 < m) (hn : n ≤ m) (ht : 0 < t)
    {u : ℝ} (hu : t ≤ 2*u) (p : Cell L) (r : ℕ) (g : Gauge L) :
    PolarTravel p r (2*m) (spent C t n m) (high g x y κ u) := by
  let c := chart (matrix_star g x y κ)
  have hs := matrix_skew g x y κ
  have hv := soft_limits c hs (ht.trans_le hu)
  have he := matrix_bounded hx hy hk g
  have hd := matrix_rows hL p r g x y κ
  have hf := h.wider hm hn ht hu
  have ha : 0 ≤ spent C t n m := div_nonneg h.pos (by positivity)
  have hb (z : ℝ) : |mask (2*u) z| ≤ 1 := by
    rw [abs_of_nonneg (mask_range _ _).1]
    exact (mask_range _ _).2
  refine ⟨c.star_eval _,hv.1,hv.2,travel_func c he hd hb ha hf,?_⟩
  rw [high,Chart.eval_transpose _ hs]
  exact travel_func c he hd (fun z => hb (-z)) ha hf.reverse

omit [NeZero L] in
theorem pad_symm (p : Cell L) (s : ℕ) : (pad p s)ᵀ = pad p s := diagonal_transpose _

end Shell
end Kitaev
