module

public import Chiral.LocalSeed

/-!
# Exact eight-cell-radius restriction of the compressed filters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

variable {α β γ : Kind} {o : Cell L}

theorem isolate_seed (hl : Even L) (s : Cell L → ℝ) (p : Cell L) (α : Kind) :
    ∃ μ, Cross (seed s p α) (Kitaev.mask μ) 1 ∧
      ∀ q, 4 < rad p q → ∀ β, Cross (seed s q β) (Kitaev.mask μ) 0 := by
  let μ := fun r => if rad p r ≤ 2 then detector hl α r else 0
  refine ⟨μ,seed_detect hl α (fun _ hr => ite_eq_left hr),?_⟩
  intro q hq β
  apply seed_quiet
  intro t ht
  have h := rad_triangle p t q
  rw [rad_symm t q] at h
  exact ite_eq_right (by omega)

theorem distant_two (hl : Even L) (hd : 8 < rad p q) :
    flat L * bicom x y w (seed s p α) (seed s q β) * flat L = 0 := by
  obtain ⟨μ,hp,hq⟩ := isolate_seed hl s p α
  exact vanish_two hp (hq q (by omega) β) (by decide) _ _ _

theorem distant_three (hl : Even L) (hd : 8 < rad p q ∨ 8 < rad p o) :
    flat L * tricom x y w (seed s p α) (seed s q β) (seed s o γ) * flat L = 0 := by
  have hp : 4 < rad p q ∧ 4 < rad p o ∨ 4 < rad q p ∧ 4 < rad q o ∨
      4 < rad o p ∧ 4 < rad o q := by
    rw [rad_symm q p,rad_symm o p,rad_symm o q]
    have he := rad_triangle p o q
    rw [rad_symm o q] at he
    have hu := rad_triangle p q o
    omega
  rcases hp with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨μ,hi,hn⟩ := isolate_seed hl s p α
    exact vanish_three hi (hn q ha β) (hn o hb γ) (by decide) _ _ _
  · obtain ⟨μ,hi,hn⟩ := isolate_seed hl s q β
    exact vanish_three (hn p ha α) hi (hn o hb γ) (by decide) _ _ _
  obtain ⟨μ,hi,hn⟩ := isolate_seed hl s o γ
  exact vanish_three (hn p ha α) (hn q hb β) hi (by decide) _ _ _

theorem distant_linear_two (hl : Even L) (hd : 8 < rad p q) :
    flat L * bicom x y w (linearAt s J h p) (linearAt s J h q) * flat L = 0 := by
  simp only [linearAt,bicom_sum1,bicom_sum2,bicom_real1,bicom_real2,Finset.mul_sum,
    Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,distant_two hl hd,smul_zero,Finset.sum_const_zero]

theorem distant_linear_three (hl : Even L) (hd : 8 < rad p q ∨ 8 < rad p o) :
    flat L * tricom x y w (linearAt s J h p) (linearAt s J h q)
      (linearAt s J h o) * flat L = 0 := by
  simp only [linearAt,tricom_sum1,tricom_sum2,tricom_sum3,tricom_real1,tricom_real2,tricom_real3,
    Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,distant_three hl hd,
    smul_zero,Finset.sum_const_zero]

def nearby (F : Cell L → Obs L) (p : Cell L) := ∑ q ∈ Propagation.cells p 8, F q

theorem restrict_two (p : Cell L) (G : Cell L → Obs L)
    (hd : ∀ q, 8 < rad p q → flat L * bicom x y w X (G q) * flat L = 0) :
    flat L * bicom x y w X (∑ q, G q) * flat L =
      flat L * bicom x y w X (nearby G p) * flat L := by
  simp only [nearby,bicom_sum2,Finset.mul_sum,Finset.sum_mul]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun q _ hn =>
    hd q (lt_of_not_ge (mt cells_mem.mpr hn))

theorem restrict_three (p : Cell L) (G F : Cell L → Obs L)
    (hd : ∀ q o, 8 < rad p q ∨ 8 < rad p o →
      flat L * tricom x y w X (G q) (F o) * flat L = 0) :
    flat L * tricom x y w X (∑ q, G q) (∑ o, F o) * flat L =
      flat L * tricom x y w X (nearby G p) (nearby F p) * flat L := by
  rw [nearby,nearby,tricom_sum2,tricom_sum2]
  simp only [tricom_sum3,Finset.mul_sum,Finset.sum_mul]
  symm
  trans ∑ q ∈ Propagation.cells p 8, ∑ o, flat L * tricom x y w X (G q) (F o) * flat L
  · refine Finset.sum_congr rfl fun q _ => ?_
    exact Finset.sum_subset (Finset.subset_univ _) fun o _ hn =>
      hd q o (.inr (lt_of_not_ge (mt cells_mem.mpr hn)))
  exact Finset.sum_subset (Finset.subset_univ _) fun q _ hn =>
    Finset.sum_eq_zero fun o _ => hd q o (.inl (lt_of_not_ge (mt cells_mem.mpr hn)))

end PlaneSpin
end Kitaev
