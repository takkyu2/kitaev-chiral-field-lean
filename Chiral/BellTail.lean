module

public import Chiral.Bell

/-!
# A one-sided frequency window and uniform control of the discarded tails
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

def smear (b M x : ℝ) := (mass b)⁻¹ * ∫ y in Set.Ioc 0 M, bell b (y+x)
def tail (b g : ℝ) := 2 * exp (-(b/2)*g^2)

theorem tail_pos (b g : ℝ) : 0 < tail b g := by unfold tail; positivity

theorem smear_mem (hb : 0 < b) (M x : ℝ) : smear b M x ∈ Set.Icc (0:ℝ) 1 := by
  have hpos := mass_pos hb
  unfold smear
  constructor
  · exact mul_nonneg (by positivity) (integral_nonneg fun _ => (bell_pos _ _).le)
  rw [inv_mul_le_iff₀ hpos,mul_one]
  apply (setIntegral_le_integral ((bell_int hb).comp_add_right x)
    (Filter.Eventually.of_forall fun _ => (bell_pos _ _).le)).trans_eq
  rw [integral_add_right_eq_self,bell_integral]

theorem bell_small (hb : 0 < b) (hx : g^2 ≤ s^2) :
    bell b s ≤ exp (-(b/2)*g^2) * bell (b/4) s := by
  rw [bell,bell,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hx hb.le,mul_nonneg hb.le (sq_nonneg s)]

theorem cut_small {S : Set ℝ} (hs : MeasurableSet S) (hb : 0 < b)
    (h : ∀ y ∈ S, g^2 ≤ (y+s)^2) :
    (mass b)⁻¹ * (∫ y in S, bell b (y+s)) ≤ tail b g := by
  rw [inv_mul_le_iff₀ (mass_pos hb)]
  have hi := ((bell_int (show 0 < b/4 by positivity)).comp_add_right s).const_mul
    (exp (-(b/2)*g^2))
  apply (setIntegral_mono_on ((bell_int hb).comp_add_right s).integrableOn hi.integrableOn hs
    (fun y hy => bell_small hb (h y hy))).trans
  apply (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ =>
    mul_nonneg (exp_pos _).le (bell_pos _ _).le)).trans_eq
  rw [integral_const_mul,integral_add_right_eq_self,bell_integral,mass_quarter hb,tail]
  ring

theorem window_small (hb : 0 < b) (hg : 0 ≤ g) (hs : g ≤ s) (M : ℝ) :
    smear b M s ≤ tail b g := by
  apply cut_small measurableSet_Ioc hb
  intro y hy
  exact pow_le_pow_left₀ hg (by linarith [hy.1]) _

theorem window_large (hb : 0 < b) (hg : 0 ≤ g) (hs : s ≤ -g) (hM : g ≤ M+s) :
    1 - smear b M s ≤ tail b g := by
  have he := integral_add_compl (measurableSet_Ioc (a := 0) (b := M))
    ((bell_int hb).comp_add_right s)
  rw [integral_add_right_eq_self (μ := volume),bell_integral] at he
  have hh := cut_small (S := (Set.Ioc 0 M)ᶜ) (s := s) (g := g)
    measurableSet_Ioc.compl hb (by
      intro y hy
      rcases le_or_gt y 0 with h|h
      · rw [← neg_sq (y+s)]
        exact pow_le_pow_left₀ hg (by linarith) _
      have ht : M < y := lt_of_not_ge (fun hh => hy ⟨h,hh⟩)
      exact pow_le_pow_left₀ hg (by linarith) _)
  unfold smear
  rw [sub_le_iff_le_add]
  apply le_trans _ (add_le_add_left hh _)
  rw [← mul_add,add_comm,he,inv_mul_cancel₀ (mass_pos hb).ne']

end Thermal
end Kitaev
