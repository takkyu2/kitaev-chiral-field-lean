module

public import Chiral.StringWick

/-!
# Physical blocks of arbitrary Majorana words and sector selection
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

theorem word_mean (U R : Obs L) (l : List Spot) :
    moment U R l = mean R (physicalWord U l) := by
  rw [moment,physicalWord,← fromBlocks_toBlocks (productOp U l)]
  simp [mean,plus,fromBlocks_multiply,trace,Fintype.sum_sum_type]

theorem word_two (U : Obs L) (s t : Spot) :
    physicalWord U [s,t] = star (carried U (locate L s)) * carried U (locate L t) := by
  simp [physicalWord,productOp,gamma_prod]

theorem word_pair (U : Obs L) (s t : Spot) (l : List Spot) :
    physicalWord U (s::t::l) =
      star (carried U (locate L s)) * carried U (locate L t) * physicalWord U l := by
  have he : productOp U (s::t::l) =
      gamma (carried U) (locate L s) * gamma (carried U) (locate L t) * productOp U l :=
    (mul_assoc _ _ _).symm
  rw [physicalWord,physicalWord,he,gamma_prod,← fromBlocks_toBlocks (productOp U l)]
  simp [fromBlocks_multiply]

theorem word_sheet (hu : U ∈ unitary (Obs L)) (g : Gauge L) (l : List Spot) :
    Commute (dress U (sector g)) (physicalWord U l) := by
  have ht (i : Pin L) : Commute (carried U i) (dress U (sector g)) := by
    rw [carried,Commute,SemiconjBy,← dress_mul hu,← dress_mul hu,(string_comm g i).eq]
  have hc : Commute (both (dress U (sector g))) (productOp U l) :=
    word_commute fun i _ => both_gamma (dress_herm _ (sector_herm _)) _ (ht (locate L i))
  have h := hc.eq
  rw [← fromBlocks_toBlocks (productOp U l)] at h
  have he := congrArg (fun A : Op (Space L ⊕ Space L) => A.toBlocks₁₁) h
  simpa [Commute,SemiconjBy,both,physicalWord,fromBlocks_multiply] using he

theorem word_off (hp : Slice g x y κ P) (hr : Slice k x y κ R) (hn : g ≠ k)
    (hu : U ∈ unitary (Obs L)) (l : List Spot) :
    dress U P * physicalWord U l * dress U R = 0 := by
  have he : dress U P * dress U (sector k) = 0 := by
    rw [← dress_mul hu,← hp.right,mul_assoc,show sector g * sector k = 0 from
      (loop_checks L).joint_orthogonal hn,mul_zero,dress,mul_zero,zero_mul]
  rw [← hr.support,dress_mul hu,mul_assoc,← mul_assoc (physicalWord U l),
    ← (word_sheet hu k l).eq,← mul_assoc,← mul_assoc,he,zero_mul,zero_mul]

end Effective
end Kitaev
