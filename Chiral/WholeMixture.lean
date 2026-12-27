module

public import Chiral.WholeVacuum

/-!
# Reduction to three signed Gaussian sheets for arbitrary band states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective Majorana FluxBound Matter Bloch Soft
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

open QuasiFree Schedule
variable {D F : Frame (Space L)}

theorem mixture (hm : NearModel x y m) (hl : Even L)
    (hL : sizeCut (exchange x y) m ≤ L) (hD : Diagonalizes (exactH L x y m) D)
    (hu : U ∈ unitary (Obs L)) (hF : band F = dress U (band D)) (hr : InBand F R) :
    ∃ (w : Fin 3 → ℂ) (f : Fin 3 → Gauge L),
      (∑ a, w a) = 1 ∧ (∀ a, ‖w a‖ ≤ 1) ∧
      ∀ l, mean R (observed U l) =
        ∑ a, w a * wick (onGrid (f a) (occupied x y m)) l := by
  obtain ⟨e,V,he,hV,_,heq⟩ := three_vacua hm hl hL hD
  let P a := dress U (V a)
  have hs : ∑ a, P a = band F := by
    rw [hF,← heq]
    simp only [P,dress,Finset.mul_sum,Finset.sum_mul]
  have hp a : IsStarProjection (P a) := proj_dress hu (hV a).1.proj
  have hn a : (P a).rank = 1 :=
    (rank_dress hu (hV a).1.proj).trans ((hV a).1.rank_one (size_ge hL) hl (hV a).2)
  refine ⟨fun a => mean R (P a),e,?_,
    fun a => (norm_mean_le hr.1 _).trans (Swap.proj_norm (hp a)),?_⟩
  · rw [← mean_sum,hs,mean_comm,mean,hr.2,hr.1.2]
  intro l
  have hh : band F * observed U l * band F =
      ∑ a, mean (P a) (observed U l) • P a := by
    rw [← hs,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,Finset.sum_eq_single a]
    · exact Swap.pure_compress (hp a) (hn a) _
    · exact fun b _ h => mixed_zero (hV a).1 (hV b).1 (hV b).2 (he.ne h.symm) hl hu _
    simp
  rw [← hr.1.compress (band_hermitian F) hr.2,hh,mean_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mean_smul,mul_comm]
  exact congrArg (mean R (P a) * ·)
    (slice_wick (hV a).1 (hV a).2 hl (size_ge hL) hm.hx hm.hy hm.mass hu l)

end BulkCAR
end Kitaev
