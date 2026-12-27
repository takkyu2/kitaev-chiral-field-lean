module

public import Chiral.ThreeSheets
public import Chiral.SpinSymbol

/-!
# Three distinct spin structures in the transported band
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

open Schedule

theorem cross_vacua (hp : Slice g x y κ P) (hr : Slice k x y κ R) (hn : g ≠ k)
    (hu : U ∈ unitary (Obs L)) (i j : Pin L) :
    dress U P * (star (carried U j) * carried U i) * dress U R = 0 := by
  have hc := congrArg star (string_comm k j).eq
  rw [star_mul,star_mul,(sector_herm _).star_eq] at hc
  have ht : Commute (star (stringLeg j) * stringLeg i) (sector k) :=
    Commute.mul_left hc.symm (string_comm _ _)
  rw [carried,carried,dress_star,← dress_mul hu,← dress_mul hu,← dress_mul hu,
    ← hp.right,← hr.support,mul_assoc _ _ (sector k * R),← mul_assoc _ (sector k),
    ht.eq,← mul_assoc,mul_assoc P,← mul_assoc (sector g),show sector g * sector k = 0 from
      (loop_checks L).joint_orthogonal hn,zero_mul,mul_zero,zero_mul,dress,mul_zero,zero_mul]

theorem physical_triplet (hm : NearModel x y κ) (hl : Even L)
    (hL : sizeCut (exchange x y) κ ≤ L) (hD : Diagonalizes (exactH L x y κ) D)
    (hu : U ∈ unitary (Obs L)) (hF : band F = dress U (band D)) :
    triplet U F (occupied x y κ) := by
  obtain ⟨e,V,he,hV,ho,heq⟩ := three_vacua hm hl hL hD
  have hs := size_ge hL
  have hp a := (hV a).1
  have hn a := (hV a).2
  refine ⟨fun a => dress U (V a),fun a => twist (e a),?_,?_,?_,?_⟩
  · rw [hF,← heq]
    simp only [dress,Finset.mul_sum,Finset.sum_mul]
  · intro a b hab
    apply he
    apply ((hp a).live (hn a)).unique hs hl ((hp b).live (hn b))
    intro c
    rw [← twist_pow hl,← twist_pow hl]
    exact congrFun hab c
  · intro a
    have hproj := proj_dress hu (hp a).proj
    have hr : (dress U (V a)).rank = 1 :=
      (rank_dress hu (hp a).proj).trans ((hp a).rank_one hs hl (hn a))
    refine ⟨hproj,hr,⟨Swap.pure_state hproj hr,?_⟩,fun b => ⟨twist_norm _ _,?_⟩,?_,
      slice_symbol (hp a) (hn a) hs hl hm.hx hm.hy hm.mass hu⟩
    · rw [hF,← dress_mul hu,← heq,Finset.sum_mul,Finset.sum_eq_single a]
      · rw [(hp a).proj.isIdempotentElem.eq]
      · exact fun b _ hb => ho _ _ hb
      simp
    · rw [twist_pow hl]; exact wind_sign _ _
    rw [twist_pow hl,twist_pow hl]
    exact ((hp a).present (hn a)).2
  intro a b hab
  refine ⟨?_,cross_vacua (hp a) (hp b) (he.ne hab) hu⟩
  rw [← dress_mul hu,ho _ _ hab,dress,mul_zero,zero_mul]

end Effective
end Kitaev
