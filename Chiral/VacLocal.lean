module

public import Chiral.Covariance
public import Chiral.Slice

/-!
# Local comparisons on the rank-one spin slices
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Bloch Patch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ : ℝ} {g k : Gauge L} {P Q X : Obs L}
variable {i : Site L} {p : Cell L} {r R n : ℕ}

theorem Slice.present (h : Slice g x y κ P) (hp : P ≠ 0) :
    nflux g = 0 ∧ ¬periodic g := by
  by_contra hn
  exact hp (h.active hn)

theorem Slice.live (h : Slice g x y κ P) (hp : P ≠ 0) : Live g := by
  have he := h.dim
  rw [ite_eq_left (h.present hp)] at he
  rw [Live,← he]
  exact mt (nonneg_iff_posSemidef.mp h.proj.nonneg).trace_eq_zero_iff.mp hp

theorem Slice.rank_one (h : Slice g x y κ P) (hL : 2 ≤ L) (hl : Even L) (hp : P ≠ 0) :
    P.rank = 1 := by
  have he := h.dim
  rw [trace_projector h.proj.isSelfAdjoint h.proj.isIdempotentElem.eq,
    ite_eq_left (h.present hp),(h.live hp).trace_one hL hl] at he
  exact_mod_cast he

theorem Slice.cross_zero (h : Slice g x y κ P) (h' : Slice k x y κ Q)
    (hL : 2 ≤ L) (hl : Even L) (hn : g ≠ k) (hp : Corner i r p) (ho : Local i r X) :
    P * X * Q = 0 := by
  by_cases ht : P = 0
  · simp [ht]
  by_cases hu : Q = 0
  · simp [hu]
  have he := local_cancel hL hl (h.live ht) (h'.live hu) hn hp ho
  rw [← h.right,← h'.support,← mul_assoc, mul_assoc P _ X,mul_assoc P,he,
    mul_zero,zero_mul]

theorem mean_conjugate {T : Obs L} (ht : T ∈ unitary (Obs L)) (hc : Commute X T)
    (P : Obs L) : mean (dress T P) X = mean P X := by
  have he : dress T X = X := by rw [dress,← hc.eq,mul_assoc,ht.2,mul_one]
  have hv := unitary_trace ht (P*X)
  change trace (dress T (P*X)) = _ at hv
  rw [dress_mul ht,he] at hv
  exact hv

theorem Slice.means (h : Slice g x y κ P) (h' : Slice k x y κ Q)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hb : |κ| ≤ 1)
    (hc : Corner i R p) (hn : r+(n*4+2) ≤ R) (ho : Local i r X) :
    ‖mean P X - mean Q X‖ ≤
      4 * (Fintype.card (Pin L):ℝ)^2 * SignApprox.err (bulkGap x y κ / 32) n * ‖X‖ := by
  let T := seam hl p (switches g k)
  have ht : TwistAt p (switches g k) T := seam_spec hL hl _ _
  have hs := takes_to hL hl (h.live hp) (h'.live hq) ht
  have h1 := (h.present hp).1
  have h2 := (h'.present hq).1
  have hP := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl h1 hx hy hk)
  have hQ := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl h2 hx hy hk)
  have hf := two_dress ht.unit (h.counts hp)
  rw [ht.on_sector,hs,countAt,ht.form] at hf
  have he := ht.nearby hl h1 (by rw [hs]; exact h2) hx hy hk hb hc hn ho
  rw [hs] at he
  have hv := Swap.physical_bound (legs L) _ (sector_proj k) (leg_sector k) hQ (ht.polar hP)
    (h'.counts hq) (h'.rank_one hL hl hq) hf
    ((rank_dress ht.unit h.proj).trans (h.rank_one hL hl hp)) he
    (SignApprox.err_pos _ _).le
  have ha : Corner i r p := ⟨by have := hc.1; omega,by have := hc.2; omega⟩
  rwa [mean_conjugate ht.unit (seam_local hl ha ho _)] at hv

end Paths
end Kitaev
