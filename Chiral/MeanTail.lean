module

public import Chiral.SubtractMean
public import Chiral.StartingBand

/-!
# Using reference indistinguishability for dressed observables with a polynomial tail
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

open Scale
variable {L : ℕ} [NeZero L] {p q : Cell L} {B N n j k l s : ℕ}
variable {H K D A X Y P Q R U V : Obs L} {F G : Frame (Space L)}
variable {a b c e f g m r t u v w ε δ : ℝ}

theorem extend_indist (hp : IsStarProjection P) (hi : Indist P (p,false) s ε)
    (he : 0 ≤ ε) (hv : v^12 ≤ ε*((s:ℝ)+1)^12) (hx : Envelope p 12 X a v) :
    ∃ z : ℂ, ‖P*X*P-z • P‖ ≤ 2*ε*a := by
  obtain ⟨hl,_,hk,_⟩ := Propagation.cut_spec (p,false) s X
  let Y := Propagation.cut (p,false) s X
  obtain ⟨z,hz⟩ := hi _ hl
  have hh : ‖X-Y‖ ≤ ε*a := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((s:ℝ)+1)^12)
    exact ((hx.tail s).trans (mul_le_mul_of_nonneg_left hv hx.nn)).trans_eq (by ring)
  refine ⟨z,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub (P*X*P) (P*Y*P) _).trans
  rw [← sub_mul,← mul_sub]
  have ht := (proj_right hp (P*(X-Y))).trans ((proj_left hp _).trans hh)
  exact (add_le_add ht (hz.trans (mul_le_mul_of_nonneg_left (hk.trans hx.norm) he))).trans_eq (by ring)

theorem remove_mean (hi : Indist (band F) (p,false) s ε)
    (he : 0 ≤ ε) (hv : v^12 ≤ ε*((s:ℝ)+1)^12) (hx : Envelope p 12 X a v)
    (hh : X.IsHermitian) (hq : IsStarProjection Q)
    (ho : (1-Q)*X*Q = 0) (hd : ‖band F-Q‖ ≤ ε) :
    ∃ r : ℝ, |r| ≤ a ∧ ‖(X-r • (1:Obs L))*band F‖ ≤ 6*ε*a := by
  obtain ⟨R,hr,hs⟩ := band_nonempty F
  obtain ⟨z,hz⟩ := extend_indist (band_proj _) hi he hv hx
  exact subtract_mean (band_proj _) hr hs hh hx.norm hz
    ((cross_stable (band_proj _) hq ho hd).trans (mul_le_mul_of_nonneg_left hx.norm (by positivity)))

theorem clip_layer (hf : Diagonalizes H F) (hc : Clear H g) (hh : X.IsHermitian)
    (hx : Envelope p 12 X a v) (hv : 1 ≤ v)
    (hr : |r| ≤ a) (hm : ‖(X-r • (1:Obs L))*band F‖ ≤ 6*ε*a)
    (ht : 24*ε*(L:ℝ)^6 ≤ 1) :
    ∃ Z : Obs L, Z.IsHermitian ∧ Kills H (E H 1+2*g) Z ∧ Envelope p 6 Z (4*a) v ∧
      ‖X-r • (1:Obs L)-Z‖ ≤ 12*ε*a := by
  let P := band F
  let W := X-r • (1:Obs L)
  let Z := Shell.clip (1-P) W
  have hp : IsStarProjection P := band_proj _
  have hw : W.IsHermitian := hh.sub (isHermitian_one.smul (star_trivial r))
  have hg : ‖W-Z‖ ≤ 12*ε*a := (high_error hp hw hm).trans_eq (by ring)
  have hz : Z*P = 0 := by
    unfold Z
    rw [Shell.clip,mul_assoc _ (1-P) P,sub_mul 1 P P,
    one_mul,hp.isIdempotentElem.eq,sub_self,mul_zero]
  have hk := kill_complement (g := g) hc.herm hf (by linarith [hc.gap,hc.pos]) hz
  refine ⟨Z,herm_clip hp.one_sub hw,hk,?_,hg⟩
  have ha := hx.nn
  have hl := zero_le_one.trans hv
  have hs : 2*‖W-Z‖*(L:ℝ)^6 ≤ a := by
    linarith only [mul_le_mul_of_nonneg_left ht ha,mul_le_mul_of_nonneg_right hg
      (show 0 ≤ (L:ℝ)^6 by positivity)]
  have hn : ‖W-Z‖ ≤ a := by
    have ht' : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    linarith only [hs,le_mul_of_one_le_right (norm_nonneg (W-Z)) (one_le_pow₀ ht' (n := 6)),
      norm_nonneg (W-Z)]
  have he : Envelope p 6 (W-Z) a v := Envelope.everywhere p hl hn
    (hs.trans (le_mul_of_one_le_right ha (one_le_pow₀ hv)))
  have hs' : Envelope p 6 (r • (1:Obs L)) a v := by
    rw [← Complex.coe_smul]
    exact scalar_envelope _ _ hl (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hr)
  have hr' : Envelope p 6 W (2*a+a) v := (hx.sharpen hl (by decide)).sub hs'
  have hy := hr'.sub he
  rw [sub_sub_cancel,show 2*a+a+a = 4*a by ring] at hy
  exact hy

end FinalStep
end Kitaev
