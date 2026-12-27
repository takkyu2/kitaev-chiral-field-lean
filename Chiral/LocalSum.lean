module

public import Chiral.VacLocal
public import Chiral.Window

/-!
# Local compression on the sum of the three spin vacua
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Bloch Patch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ : ℝ} {P : Gauge L → Obs L}
variable {i : Site L} {p : Cell L} {r R n : ℕ} {X : Obs L}

theorem slice_weight (hs : ∀ g, Slice g x y κ (P g)) (hL : 2 ≤ L) (hl : Even L) :
    ∑ g, (P g).rank = 3 := by
  have hp := slices_project hs
  have he := trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq
  rw [slices_rank hL hl hs,trace_sum] at he
  simp_rw [fun g => trace_projector (hs g).proj.isSelfAdjoint
    (hs g).proj.isIdempotentElem.eq] at he
  exact_mod_cast he

theorem slice_exists (hs : ∀ g, Slice g x y κ (P g)) (hL : 2 ≤ L) (hl : Even L) :
    ∃ g, P g ≠ 0 := by
  by_contra! he
  have hh := slice_weight hs hL hl
  simp [he] at hh

theorem slice_sum (hs : ∀ g, Slice g x y κ (P g)) (hL : 2 ≤ L) (hl : Even L)
    (hp : Corner i r p) (ho : Local i r X) :
    (∑ g, P g) * X * (∑ g, P g) = ∑ g, mean (P g) X • P g := by
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum,Finset.sum_eq_single g]
  · by_cases hg : P g = 0
    · simp [hg]
    exact Swap.pure_compress (hs g).proj ((hs g).rank_one hL hl hg) _
  · exact fun k _ h => (hs g).cross_zero (hs k) hL hl h.symm hp ho
  simp

def localError (L : ℕ) (x y κ : ℝ) (n : ℕ) :=
  12 * (2*(L:ℝ)^2)^2 * SignApprox.err (bulkGap x y κ / 32) n

theorem local_slices (hs : ∀ g, Slice g x y κ (P g)) (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ maxMass 80)
    (hp : Corner i R p) (hn : r + (n*4+2) ≤ R) (ho : Local i r X) :
    ∃ c : ℂ, ‖(∑ g, P g) * X * (∑ g, P g) - c • (∑ g, P g)‖ ≤
      localError L x y κ n * ‖X‖ := by
  obtain ⟨k,hk'⟩ := slice_exists hs hL hl
  let c := mean (P k) X
  let b := 4 * (Fintype.card (Pin L):ℝ)^2 * SignApprox.err (bulkGap x y κ / 32) n * ‖X‖
  have ht : 0 ≤ b := by
    have := SignApprox.err_pos (bulkGap x y κ / 32) n
    unfold b
    positivity
  have ha : Corner i r p := ⟨by have := hp.1; omega,by have := hp.2; omega⟩
  refine ⟨c,?_⟩
  rw [slice_sum hs hL hl ha ho,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ g, b * ((P g).rank:ℝ))
  · apply Finset.sum_le_sum
    intro g _
    by_cases hg : P g = 0
    · simp [hg]
    have he := (hs g).means (hs k) hg hk' hL hl hx hy hk (hm.trans (maxMass_le _)) hp hn ho
    rw [← sub_smul,norm_smul,(hs g).rank_one hL hl hg,Nat.cast_one]
    exact mul_le_mul he (Swap.proj_norm (hs g).proj) (norm_nonneg _) ht
  rw [← Finset.mul_sum,← Nat.cast_sum,slice_weight hs hL hl,localError]
  have hd : Fintype.card (Pin L) = 2 * L^2 := by
    simp [Pin,Cell,ZMod.card,sq,two_mul]
  unfold b
  rw [hd]
  push_cast
  exact le_of_eq (by ring)

end Paths

namespace Physical
variable {d : Type} [Fintype d] [DecidableEq d] {P X R S : Op d} {c : ℂ} {ε : ℝ}

theorem compress_expect (hp : IsStarProjection P) (hr : State R) (hz : P*R = R)
    (he : ‖P * X * P - c • P‖ ≤ ε) : ‖mean R X - c‖ ≤ ε := by
  have hh := (norm_mean_le hr _).trans he
  have ht : mean R P = 1 := by rw [mean,trace_mul_comm,hz,hr.2]
  rw [mean_sub,hr.compress hp.isSelfAdjoint hz,mean_smul,ht,mul_one] at hh
  exact hh

theorem compress_compare (hp : IsStarProjection P) (hr : State R) (hz : P*R = R)
    (hs : State S) (ht : P*S = S) (he : ‖P * X * P - c • P‖ ≤ ε) :
    ‖mean R X - mean S X‖ ≤ 2*ε := by
  have hh := compress_expect hp hr hz he
  have hk := compress_expect hp hs ht he
  rw [norm_sub_rev] at hk
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh hk)

end Physical
end Kitaev
