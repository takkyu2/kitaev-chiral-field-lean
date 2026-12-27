module

public import Chiral.StartingBand

/-!
# Mesh size for one exact filtered step of a finite system
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {i j k n : ℕ}
variable {H K D A X Y P Q R U V : Op d} {F G : Frame d}
variable {a b c e f g m r s t u v w ε : ℝ}

structure Fine (b g ε c t : ℝ) : Prop where
  nonneg : 0 ≤ t
  small : 24*(linearBill b*t) ≤ g
  projector : 24/g*(quadraticBill b*t^2) ≤ ε*t
  form : quadraticBill b*t^2 ≤ c*t

theorem fine_mesh (b : ℝ) (hg : 0 < g) (he : 0 < ε) (hc : 0 < c) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ Fine b g ε c (1/n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (max (24*linearBill b/g)
    (max (24/g*quadraticBill b/ε) (quadraticBill b/c))))
  simp only [max_lt_iff] at hn
  obtain ⟨hp,h₁,h₂,h₃⟩ := hn
  rw [div_lt_iff₀ hg] at h₁
  rw [div_lt_iff₀ he] at h₂
  rw [div_lt_iff₀ hc] at h₃
  refine ⟨n,hp,by positivity,?_,?_,?_⟩
  · field_simp; linarith only [h₁]
  · rw [← mul_assoc (24/g),sq (1/(n:ℝ)),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    field_simp at h₂ ⊢; linarith only [h₂]
  rw [sq (1/(n:ℝ)),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp; linarith only [h₃]

def radiusBill (A V : Op d) (g : ℝ) :=
  ‖A‖+‖V‖+(2*Real.pi*moment 1)*‖V‖/g

theorem finite_bounds (A V : Op d) (hg : 0 < g) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖A+t • V‖ ≤ radiusBill A V g ∧ ‖V‖ ≤ radiusBill A V g ∧
      (2*Real.pi*moment 1)*‖V‖/g ≤ radiusBill A V g := by
  have := moment_nn 1
  unfold radiusBill
  have hp : 0 ≤ 2*Real.pi*moment 1*‖V‖/g := by positivity
  refine ⟨(norm_add_le _ _).trans ?_,by linarith [norm_nonneg A],by linarith [norm_nonneg A,norm_nonneg V]⟩
  rw [norm_smul,Real.norm_of_nonneg ht]
  linarith [mul_le_of_le_one_left (norm_nonneg V) hu]

theorem Fine.next_gap (h : Fine b g ε c t) (hd : 4 ≤ Fintype.card d) (hg : 0 < g)
    (hh : H.IsHermitian) (hk : K.IsHermitian) (hs : g ≤ spacing H) (hb : ‖K-H‖ ≤ b*t) :
    E K 3 < E K 4 := by
  have hv := spectral_weyl_le hk hh (k := 2) (by omega) hb
  have hu := spectral_weyl_le hh hk (k := 3) hd ((norm_sub_rev H K).trans_le hb)
  have he := h.small
  unfold linearBill at he
  unfold spacing at hs
  norm_num only [Nat.reduceAdd] at hv hu
  linarith only [hv,hu,he,hs,hg,mul_nonneg (sq_nonneg b) h.nonneg]

end FinalStep
end Kitaev
