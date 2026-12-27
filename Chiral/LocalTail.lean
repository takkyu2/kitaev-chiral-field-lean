module

public import Chiral.StartCone
public import Chiral.BracketCost
public import Chiral.TailPiece

/-!
# Duhamel remainders at a prescribed large length
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {T S : Obs L → Obs L} {d e g z : ℝ}

variable {U : Obs L}

theorem tail_symm (hu : star U = -U) (hx : X.IsHermitian) (k : ℕ) :
    (tail U X k).IsHermitian := by
  change star _ = _
  rw [tail,show star (∫ t in (0:ℝ)..1, weighted U X k t) =
    ∫ t in (0:ℝ)..1, star (weighted U X k t) from
      ((starL ℝ : Obs L ≃L[ℝ] Obs L).toContinuousLinearMap.intervalIntegral_comp_comm
        ((weighted_cont U X k).intervalIntegrable _ _)).symm]
  apply intervalIntegral.integral_congr
  intro t _
  change star (weighted U X k t) = _
  rw [weighted,star_smul,star_trivial (Frequency.kernel k t),flow_dress hu,
    (dress_herm _ hx).star_eq]

theorem bracket_symm (hu : star U = -U) (hx : X.IsHermitian) :
    (bracket X U).IsHermitian := by
  change star _ = _
  rw [bracket,star_sub,star_mul,star_mul,hu,hx.star_eq,neg_mul,mul_neg]
  abel

theorem short_tail (hB : 0 < B) (hc : 1 ≤ c) (hw : watchPrice (n+m+8) ≤ c)
    (hh : c*B ≤ v) (hv : (c*B)^(m+8) ≤ v^m)
    (hu : star U = -U) (hs : Small B (n+m+8+4+6) U b) (hb : B^2*b ≤ 1)
    (hx : Envelope p n X a v) (k : ℕ) :
    Envelope p n (tail U X k) (cutCost n m * a) v := by
  have hh' (t : ℝ) (ht : |t| ≤ 1) : Envelope p n (flow U t X) (cutCost n m * a) v := by
    have ht' : (B:ℝ)^2*b*|t| ≤ 1 := (mul_le_mul_of_nonneg_right hb (abs_nonneg t)).trans (by rwa [one_mul])
    have hr := fixed_reach hu (by omega) hB hc hw hs ht'
    exact hr.cut (by positivity) hh hv hx
  refine ⟨tail_apply U X k (ContinuousLinearMap.id ℂ _) (fun t ht => (hh' t ht).norm),fun r => ?_⟩
  rw [← le_div_iff₀ (by positivity)]
  exact tail_apply _ _ _ _ (fun t ht => (le_div_iff₀ (by positivity)).mpr ((hh' t ht).tail r))

theorem Small.weaken (h : Small B n U b) (hm : m ≤ n) :
    Small B m U (2*b) := by
  obtain ⟨G,rfl,hG⟩ := h
  exact ⟨G,rfl,fun q => (hG q).sharpen (by positivity) hm⟩

theorem tail_bilinear (hB : 0 < B) (hc : 1 ≤ c) (hw : watchPrice (n+m+8) ≤ c)
    (hh : c*B ≤ v) (hv : (c*B)^(m+8) ≤ v^m)
    (hu : star U = -U) (hs : Small B (n+m+8+4+6) U b) (hb : B^2*b ≤ 1)
    (hx : Envelope p (n+4) X a B) (k : ℕ) :
    Envelope p n (tail U (bracket X U) k) (cutCost n m * (bracketCost n*B^2*a*(2*b))) v := by
  apply short_tail hB hc hw hh hv hu hs hb
  exact (hx.bracket hB (hs.weaken (by omega))).mono (by positivity) le_rfl
    ((le_mul_of_one_le_left (by positivity) hc).trans hh)

end Scale
end Kitaev
