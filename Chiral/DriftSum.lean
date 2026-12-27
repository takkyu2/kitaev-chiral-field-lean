module

public import Chiral.SmallStep
public import Chiral.Joins

/-!
# Cut each generator at a radius independent of the path subdivision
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

variable {n : ℕ} {C : Obs L → Prop}

theorem Change.localize (g : ℝ) (hc : Change C n W (a*t)) (hh : V.IsHermitian)
    (hf : Diagonalizes V D) (hv : Speed V 1 v) (hn : 0 < n) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∃ U : Obs L, star U = -U ∧ (∀ B, C B → Commute U B) ∧ ‖U‖ ≤ big a v n L * t ∧
      ‖drift V D (width (v+1) n) W - U‖ ≤
        16*L^4*(a*t)*exp (-(exponent (v+1) g*n)) := by
  obtain ⟨T,rfl,hT⟩ := hc
  let F (p : Cell L) := localGen V D v n (p,false) (T p)
  have hb := width_pos (v+1) (by exact_mod_cast hn : 0 < (n:ℝ))
  have he (p : Cell L) : star (F p) = -F p := gen_skew V D v n _ (hT p).2.1
  refine ⟨∑ p, F p,by rw [star_sum]; simp only [he,Finset.sum_neg_distrib],?_,?_,?_⟩
  · intro B hB
    apply Commute.sum_left
    intro p _
    rcases (hT p).2.2 with hp|hp
    · have hz : F p = 0 := by simp [F,localGen,hp,drift,act]
      rw [hz]; exact Commute.zero_left _
    exact hp _ (cut_spec _ _ _).1 _ hB
  · apply le_trans _ (big_move v n L ha ht)
    apply sum_cost
    intro p
    apply (cut_spec _ _ _).2.2.1.trans
    apply (drift_le hh hf hb _).trans
    have := (hT p).1.size
    gcongr
  rw [drift_sum,← Finset.sum_sub_distrib]
  have ht' : (exponent (v+1) g*n) ≤ (n:ℝ)/2 := by
    have hm : exponent (v+1) g ≤ 1/4 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hh' (p : Cell L) :
      ‖drift V D (width (v+1) n) (T p) - F p‖ ≤
        16*L^2*(a*t)*exp (-(exponent (v+1) g*n)) := by
    apply (gen_error hh hf hv hn (hT p).1.loc).trans
    have := (hT p).1.size
    gcongr
  exact (sum_cost hh').trans_eq (by ring)

theorem damping (v g : ℝ) (n : ℕ) :
    bell (width (v+1) n) g ≤ exp (-(exponent (v+1) g*n)) := by
  rw [bell,exp_le_exp,neg_mul,neg_le_neg_iff]
  have hm : exponent (v+1) g ≤ g^2/(16*(1+(v+1)^2)) := min_le_right _ _
  apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
  unfold width
  field_simp
  nlinarith only [show 0 ≤ (n:ℝ)*g^2 by positivity]

end Thermal
end Kitaev
