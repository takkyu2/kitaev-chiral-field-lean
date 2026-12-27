module

public import Chiral.SpatialBound

/-!
# Local Lipschitz estimates for microscopic polynomial paths
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

theorem center_herm (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (p : Cell L) :
    (Propagation.center K J h κ p).IsHermitian := by
  have hp (a b : Axis) := (pair_hermitian (bond_ne L p a) b).eq
  have ht (b : Bool) (a : Axis) := (triple_reflect hL (p,b) a).herm.eq
  have hs (b : Bool) (a : Axis) := (σ_hermitian (p,b) a).eq
  simp only [IsHermitian,Propagation.center,conjTranspose_sub,conjTranspose_add,conjTranspose_neg,
    conjTranspose_smul,conjTranspose_sum,hp,hs,ht,Complex.star_def,Complex.conj_ofReal]

def frozen (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) : SitePath L :=
  fun p _ => Propagation.center K J h κ p

theorem regular_frozen (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    Regular (frozen K J h κ : SitePath L) (strength K J h κ) := by
  refine ⟨fun p _ _ => center_herm hL _ _ _ _ _,fun p _ _ => center_piece _ _ _ _ _,?_⟩
  intro p t u _ _
  simp only [frozen,sub_self,norm_zero]
  exact mul_nonneg (center_piece K J h κ p).nonneg (abs_nonneg _)

variable {T S : SitePath L}

theorem Regular.add (h : Regular T a) (k : Regular S b) : Regular (T+S) (a+b) := by
  refine ⟨fun p t ht => (h.herm p t ht).add (k.herm p t ht),
    fun p t ht => (h.atCell p t ht).add (k.atCell p t ht),?_⟩
  intro p t u ht hu
  simp only [Pi.add_apply]
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.lip p t u ht hu) (k.lip p t u ht hu))

theorem Regular.neg (h : Regular T a) : Regular (-T) a := by
  refine ⟨fun p t ht => (h.herm p t ht).neg,fun p t ht => (h.atCell p t ht).neg,?_⟩
  intro p t u ht hu
  simp only [Pi.neg_apply,neg_sub_neg,norm_sub_rev (T p t)]
  exact h.lip p t u ht hu

def timed (T : SitePath L) : SitePath L := fun p t => (t:ℂ) • T p t

theorem Regular.timed (h : Regular T a) : Regular (Thermal.timed T) (a+a) := by
  have ha := h.nonneg
  refine ⟨fun p t ht => (h.herm p t ht).smul (by simp [IsSelfAdjoint]),?_,?_⟩
  · intro p t ht
    apply ((h.atCell _ _ ht).scale t).mono
    rw [abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ha ht.2).trans (le_add_of_nonneg_right ha)
  intro p t u ht hu
  have hh : Thermal.timed T p u - Thermal.timed T p t =
      (u:ℂ) • (T p u - T p t) + ((u-t:ℝ):ℂ) • T p t := by
    simp only [Thermal.timed,smul_sub,Complex.ofReal_sub,sub_smul]; abel
  rw [hh,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hu.1,Real.norm_eq_abs]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (h.lip p t u ht hu))
    ((mul_le_mul_of_nonneg_left (h.atCell p t ht).size (abs_nonneg _)).trans_eq (mul_comm _ _))

end Thermal
end Kitaev
