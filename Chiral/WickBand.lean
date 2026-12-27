module

public import Chiral.WordBlocks

/-!
# Exact finite mixtures of the three Gaussian vacua for all string words
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open QuasiFree
variable {t : Bool → ℂ} {V : Symbol}

open Schedule

theorem moment_mix (hm : NearModel x y κ) (hl : Even L)
    (hL : sizeCut (exchange x y) κ ≤ L) (hD : Diagonalizes (exactH L x y κ) D)
    (hu : U ∈ unitary (Obs L)) (hF : band F = dress U (band D)) (hr : InBand F R) :
    ∃ (w : Fin 3 → ℂ) (t : Fin 3 → Bool → ℂ),
      (∑ a, w a) = 1 ∧ (∀ a, ‖w a‖ ≤ 1) ∧ (∀ a b, ‖t a b‖ = 1) ∧
      ∀ l, moment U R l =
        ∑ a, w a * wick (contractions L (t a) (occupied x y κ)) l := by
  obtain ⟨e,V,he,hV,_,heq⟩ := three_vacua hm hl hL hD
  let P a := dress U (V a)
  have hs : ∑ a, P a = band F := by
    rw [hF,← heq]
    simp only [P,dress,Finset.mul_sum,Finset.sum_mul]
  have hp a : IsStarProjection (P a) := proj_dress hu (hV a).1.proj
  have hn a : (P a).rank = 1 :=
    (rank_dress hu (hV a).1.proj).trans ((hV a).1.rank_one (size_ge hL) hl (hV a).2)
  refine ⟨fun a => mean R (P a),fun a => twist (e a),?_,
    fun a => (norm_mean_le hr.1 _).trans (Swap.proj_norm (hp a)),fun _ => twist_norm _,?_⟩
  · rw [← mean_sum,hs,mean_comm,mean,hr.2,hr.1.2]
  intro l
  have hh : band F * physicalWord U l * band F =
      ∑ a, mean (P a) (physicalWord U l) • P a := by
    rw [← hs,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,Finset.sum_eq_single a]
    · exact Swap.pure_compress (hp a) (hn a) _
    · exact fun b _ h => word_off (hV a).1 (hV b).1 (he.ne h.symm) hu _
    simp
  rw [word_mean,← hr.1.compress (band_hermitian F) hr.2,hh,mean_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mean_smul,← word_mean,mul_comm]
  exact congrArg (mean R (P a) * ·)
    (sheet_wick (hV a).1 (hV a).2 (size_ge hL) hl hm.hx hm.hy hm.mass hu l)

end Effective
end Kitaev
