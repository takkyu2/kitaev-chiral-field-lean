module

public import Chiral.SpreadMap
public import Chiral.Collect
public import Chiral.BandFilter

/-!
# Propagation of the exact cross-gap inverse generator
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}

open NormedSpace

theorem exponential_le (hg : star G = -G) : ‖exp G - 1‖ ≤ ‖G‖ := by
  have hh := (convex_uIcc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => exp (s • G))
    (f' := fun s => exp (s • G)*G) (C := ‖G‖)
    (fun s _ => (hasDerivAt_exp_smul_const G s).hasDerivWithinAt)
    (fun s _ => (CStarRing.norm_coe_unitary_mul ⟨_,exp_unit hg s⟩ G).le)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa using hh

theorem gate (hg : star G = -G) (hb : ‖G‖ ≤ b*t)
    (hw : ∀ n, Scale.Small 1 (n+6) G (f n*t)) :
    Control (exp G) (fun n => rowPrice n*f n) b t := by
  refine ⟨by simpa only [one_smul] using exp_unit hg 1,(exponential_le hg).trans hb,?_,?_⟩
  · intro n p s X a hx
    have he := hx.fixed (by decide : 0 < 1) hg (hw n) (-1)
    rw [flow_dress hg,neg_smul,one_smul,star_exp,star_neg,hg,neg_neg] at he
    simpa only [Nat.cast_one,one_pow,mul_one,abs_neg,abs_one,mul_assoc] using he
  intro n p s X a hx
  have he := hx.fixed (by decide : 0 < 1) hg (hw n) 1
  rw [flow_dress hg,one_smul] at he
  simpa only [Nat.cast_one,one_pow,mul_one,abs_one,mul_assoc] using he

def watch (a v g : ℝ) (n : ℕ) := filterCost v g 1 1 (n+6)*a
def growth (a v g : ℝ) (n : ℕ) := rowPrice n * watch a v g n
def size (L : ℕ) (a v g : ℝ) :=
  (L:ℝ)^2 * a + |(L:ℝ)^2 * collect (filterCost v g 1 1) 0 * a|

theorem growth_nn (ha : 0 ≤ a) (hv : 0 ≤ v) (hg : 0 < g) (n : ℕ) :
    0 ≤ growth a v g n :=
  mul_nonneg (rowPrice_nn _) (mul_nonneg (filterCost_nn hv hg _ _ _) ha)

theorem size_ge (L : ℕ) (a v g : ℝ) :
    (L:ℝ)^2 * a ≤ size L a v g := le_add_of_nonneg_right (abs_nonneg _)

theorem small_gate (hh : H.IsHermitian) (hv : Speed H 1 v) (hd : Diagonalizes H D)
    (hg : 0 < g) (hV : Layer V 1 (a*t)) (n : ℕ) :
    Scale.Small 1 (n+6) (generator H D g V) (watch a v g n*t) := by
  obtain ⟨X,rfl,hX⟩ := hV
  rw [Frequency.generator,act_sum]
  refine ⟨_,rfl,fun p => ?_⟩
  have he := (hX p).generator hh hv hd hg (n+6)
  rw [watch,mul_assoc]
  refine ⟨he.1,fun r => ?_⟩
  simpa only [Nat.cast_one,one_pow,mul_one,Frequency.generator] using he.2 r

theorem gate_size (hh : H.IsHermitian) (hv : Speed H 1 v) (hd : Diagonalizes H D)
    (hg : 0 < g) (hV : Layer V 1 (a*t)) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ‖generator H D g V‖ ≤ size L a v g*t := by
  apply (hV.generator hh hv hd hg).norm.trans
  have he : (L:ℝ)^2 * collect (filterCost v g 1 1) 0 * a ≤ size L a v g :=
    (le_abs_self _).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ha))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he ht)

end Continuation
end Kitaev
