module

public import Chiral.Angular

/-!
# Oriented north-pole count for the occupied two-band projector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real

variable {x y κ : ℝ} {z w : ℂ}

theorem negative_node_zero (hx : Near x) (hy : Near y) :
    f x y (star (node x y)) (node y x) = 0 := by
  simpa only [← f_star,star_star,star_zero] using congrArg star (node_zero hx hy)

theorem negative_S_node (hx : Near x) (hy : Near y) :
    S (star (node x y)) (node y x) = -strength x y := by
  simpa only [star_star,S_node hx hy] using S_star (node x y) (star (node y x))

theorem jac_sign (hx : Near x) (hy : Near y) (hd : 0 < delta x y κ z w)
    (hz : ‖z‖ = 1) (hf : f x y z w = 0) :
    (0 < jacobian (occupied x y κ) z w ↔ z.im < 0) ∧
      (jacobian (occupied x y κ) z w < 0 ↔ 0 < z.im) := by
  have hw : y*(w*star z).im = z.im := by
    have h := congrArg Complex.im (show f x y z w * star z = 0 by rw [hf,zero_mul])
    rw [f,add_mul,add_mul,one_mul,mul_assoc (x:ℂ),FluxBound.scalar_phase _ hz,mul_one,
      mul_assoc (y:ℂ)] at h
    simp at h ⊢
    linarith only [h]
  have hp (t : ℝ) (ht : Near t) : 0 < amp (delta x y κ z w) t := by
    have := ht.pos
    unfold amp; positivity
  have hm := mul_pos (hp x hx) (hp y hy)
  have hz' (a b : ℝ) (ha : 0 < a) : a*b < 0 ↔ b < 0 := by
    rw [← neg_pos,← mul_neg,mul_pos_iff_of_pos_left ha,neg_pos]
  rw [jac_exact hd hf,neg_mul,← hw,neg_pos,neg_lt_zero,
    hz' _ _ hm,hz' _ _ hy.pos, mul_pos_iff_of_pos_left hm,mul_pos_iff_of_pos_left hy.pos]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem north_iff (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (p : ℂ × ℂ) :
    p ∈ northSet (occupied x y κ) ↔
      (p = posNode x y ∧ κ < 0) ∨ (p = negNode x y ∧ 0 < κ) := by
  have hp := (zero_lt_one.trans_le (strength_bounds hx hy).1)
  constructor
  · rintro ⟨h,hp'⟩
    obtain ⟨hf,hs⟩ := (occupied_north (delta_pos hx hy hk h.1 h.2)).mp hp'
    rcases node_cases hx hy h.1 h.2 hf with he|he
    · have h' : p = posNode x y := he
      rw [h'] at hs
      change κ * S (node x y) (star (node y x)) < 0 at hs
      rw [S_node hx hy] at hs
      exact Or.inl ⟨h',lt_of_not_ge fun hn => hs.not_ge (mul_nonneg hn hp.le)⟩
    have h' : p = negNode x y := he
    rw [h'] at hs
    change κ * S (star (node x y)) (node y x) < 0 at hs
    rw [negative_S_node hx hy,mul_neg,neg_lt_zero] at hs
    exact Or.inr ⟨h',(mul_pos_iff_of_pos_right hp).mp hs⟩
  rintro (⟨rfl,hn⟩ | ⟨rfl,hn⟩)
  · have h := posNode_mem hx hy
    refine ⟨h,(occupied_north (delta_pos hx hy hk h.1 h.2)).mpr ⟨node_zero hx hy,?_⟩⟩
    exact mul_neg_of_neg_of_pos hn ((S_node hx hy).symm ▸ hp)
  have h := negNode_mem hx hy
  refine ⟨h,(occupied_north (delta_pos hx hy hk h.1 h.2)).mpr ⟨negative_node_zero hx hy,?_⟩⟩
  apply mul_neg_of_pos_of_neg hn
  change S (star (node x y)) (node y x) < 0
  rw [negative_S_node hx hy]
  exact neg_neg_of_pos hp

theorem regular_value (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    ∃ p : ℂ × ℂ, northSet (occupied x y κ) = {p} ∧
      0 < κ * jacobian (occupied x y κ) p.1 p.2 := by
  have ht : 0 < height x y := lt_of_lt_of_le (by norm_num) (height_lower hx hy)
  rcases hk.lt_or_gt with h|h
  · refine ⟨posNode x y,?_,mul_pos_of_neg_of_neg h ?_⟩
    · ext p
      simp [north_iff hx hy hk,h,not_lt.mpr h.le]
    have hm := posNode_mem hx hy
    exact (jac_sign hx hy (delta_pos hx hy hk hm.1 hm.2) hm.1 (node_zero hx hy)).2.mpr ht
  refine ⟨negNode x y,?_,mul_pos h ?_⟩
  · ext p
    simp [north_iff hx hy hk,h,not_lt.mpr h.le]
  have hm := negNode_mem hx hy
  apply (jac_sign hx hy (delta_pos hx hy hk hm.1 hm.2) hm.1 (negative_node_zero hx hy)).1.mpr
  simpa [negNode] using ht

theorem chern_value (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    chern (occupied x y κ) = (if 0 < κ then (1:ℤ) else -1) := by
  obtain ⟨p,he,hs⟩ := regular_value hx hy hk
  classical
  have filt (f : ℂ × ℂ → Prop) :
      {q ∈ ({p} : Set (ℂ × ℂ)) | f q} = if f p then {p} else ∅ := by
    apply Set.ext
    intro q
    by_cases h : q = p <;> by_cases hf : f p <;> simp [h,hf]
  rw [chern,he,filt,filt]
  rcases hk.lt_or_gt with hn|hp
  · have h : jacobian (occupied x y κ) p.1 p.2 < 0 := lt_of_not_ge fun hg =>
      hs.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le hg)
    simp [h,not_lt.mpr h.le,not_lt.mpr hn.le]
  have h := (mul_pos_iff_of_pos_left hp).mp hs
  simp [h,not_lt.mpr h.le,hp]

end Bloch
end Kitaev
