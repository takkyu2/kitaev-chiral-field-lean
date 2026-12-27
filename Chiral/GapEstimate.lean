module

public import Chiral.Model

/-!
# Sharp resolvent estimates across the excitation gap
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpectralGap
open Filter
open scoped MatrixOrder

open Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {G : Submodule ℂ (E × E)} {Ω u v p q : E} {z : ℂ} {a b : ℝ}

structure Data (G : Submodule ℂ (E × E)) (Ω : E) (a : ℝ) : Prop where
  closed : IsClosed (G : Set (E × E))
  adjoint : ∀ u v, (u,v) ∈ G ↔ ∀ x y, (x,y) ∈ G → inner ℂ u y = inner ℂ v x
  unit : ‖Ω‖ = 1
  ground : (Ω,0) ∈ G
  bound : ∀ u v, (u,v) ∈ G → a * (‖u‖^2 - ‖inner ℂ Ω u‖^2) ≤ (inner ℂ u v).re

theorem Data.orth (h : Data G Ω a) (hv : (u,v) ∈ G) : inner ℂ Ω v = 0 :=
  ((h.adjoint _ _).mp h.ground _ _ hv).trans (inner_zero_left _)

theorem Data.remove (h : Data G Ω a) (hv : (u,v) ∈ G) :
    (u - inner ℂ Ω u • Ω,v) ∈ G ∧ inner ℂ Ω (u - inner ℂ Ω u • Ω) = 0 := by
  constructor
  · have hh := G.sub_mem hv (G.smul_mem (inner ℂ Ω u) h.ground)
    simpa only [Prod.mk_sub_mk,Prod.smul_mk,smul_zero,sub_zero] using hh
  · rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,h.unit]
    simp

theorem Data.unique (h : Data G Ω a) (ha : 0 < a) (hu : (u,0) ∈ G) :
    u = inner ℂ Ω u • Ω := by
  obtain ⟨hh,he⟩ := h.remove hu
  have hv := h.bound _ _ hh
  rw [he,inner_zero_right,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,Complex.zero_re] at hv
  by_contra hn
  exact (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))).not_ge hv

theorem Data.orth_lower (h : Data G Ω a) (hv : (u,v) ∈ G)
    (hu : inner ℂ Ω u = 0) (z : ℂ) : (a-z.re)*‖u‖ ≤ ‖v - z • u‖ := by
  by_cases he : u = 0
  · simp [he]
  have hh := h.bound _ _ hv
  simp only [hu,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  apply le_trans _ (norm_inner_le_norm (𝕜 := ℂ) _ _)
  apply le_trans _ (Complex.re_le_norm _)
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.sub_re]
  have ht : (z * (↑‖u‖ : ℂ)^2).re = z.re * ‖u‖^2 := by
    rw [← Complex.ofReal_pow,Complex.re_mul_ofReal]
  change _ ≤ (inner ℂ u v).re - (z * (↑‖u‖ : ℂ)^2).re
  rw [ht]
  linarith

theorem split_norm (h : inner ℂ Ω u = 0) (z : ℂ) (hu : ‖Ω‖ = 1) :
    ‖u + z • Ω‖^2 = ‖u‖^2 + ‖z‖^2 := by
  have he : inner ℂ u Ω = 0 := by rw [← inner_conj_symm,h,map_zero]
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,he,mul_zero,map_zero,norm_smul,hu,mul_one,
    mul_zero,add_zero]

theorem margin_pos (hz : z ≠ 0) (ha : z.re < a) : 0 < margin a z :=
  lt_min (norm_pos_iff.mpr hz) (sub_pos.mpr ha)

theorem Data.lower (h : Data G Ω a) (hv : (u,v) ∈ G) (hz : z ≠ 0) (ha : z.re < a) :
    margin a z * ‖u‖ ≤ ‖v - z • u‖ := by
  obtain ⟨hh,he⟩ := h.remove hv
  let r := inner ℂ Ω u
  let q := u - r • Ω
  have hu : u = q + r • Ω := (sub_add_cancel u (r • Ω)).symm
  have hq : inner ℂ Ω (v - z • q) = 0 := by rw [inner_sub_right,inner_smul_right,h.orth hv,
    show inner ℂ Ω q = 0 from he,mul_zero,sub_zero]
  have hd : v - z • u = (v - z • q) + (-(z*r)) • Ω := by
    rw [hu,smul_add,neg_smul,mul_smul]
    abel
  have hm := (margin_pos hz ha).le
  have hb : margin a z * ‖q‖ ≤ ‖v - z • q‖ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)).trans
      (h.orth_lower hh he z)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hd,hu,mul_pow,split_norm he r h.unit,split_norm hq _ h.unit,mul_add,norm_neg,norm_mul]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hb 2
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg r)) 2

end SpectralGap
end Kitaev
