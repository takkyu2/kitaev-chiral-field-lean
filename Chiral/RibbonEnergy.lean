module

public import Chiral.RibbonVector
public import Chiral.SpinCut
public import Chiral.Twirl

/-!
# Small excitation energy in the forward direction
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Frequency Shell
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}
variable {u t : Ket d} {z : ℂ}
variable {H : Op d} {F : Frame d} {w₀ M g η : ℝ}

theorem energy_size [Nonempty d] (hf : Diagonalizes H F) :
    ‖aboveFirst H‖ ≤ 2 * ‖H‖ := by
  let i : Fin (Fintype.card d) := ⟨0,Fintype.card_pos⟩
  have he : act H (F i) = (E H 1 : ℂ) • F i := WithLp.ofLp_injective 2 (hf i)
  have ht := act_le H (F i)
  rw [he,norm_smul,F.orthonormal.1,Complex.norm_real,mul_one,mul_one] at ht
  unfold aboveFirst
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_one,mul_one,two_mul]
  exact add_le_add le_rfl ht

theorem low_bound (hv : ‖v‖ = 1) (he : act (band F) v = v)
    (hw : ‖aboveFirst H * band F‖ ≤ w₀) : ‖act (aboveFirst H) v‖ ≤ w₀ := by
  simpa only [act_mul,he,hv,mul_one] using (act_le (aboveFirst H * band F) v).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

theorem bracket_above (H X : Op d) : bracket H X = bracket (aboveFirst H) X := by
  simp only [bracket,aboveFirst,sub_mul,Matrix.smul_mul,one_mul,mul_sub,
    Matrix.mul_smul,mul_one,sub_sub_sub_cancel_right]

theorem forward_cost [Nonempty d] (hf : Diagonalizes H F)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : act (band F) u = u) (hv' : act (band F) v = v)
    (hw : ‖aboveFirst H * band F‖ ≤ w₀) (hx : ‖X‖ ≤ 1) (h : ‖act X u-v‖ ≤ η) :
    ‖mean (pure u) (star X * bracket H X)‖ ≤ 2 * ‖H‖ * η + 2*w₀ := by
  rw [pure_adjoint,bracket_above,bracket,act_sub,act_mul,act_mul]
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((act_small hx u).trans hu.le)).trans ?_)
  have hh := (act_le (aboveFirst H) (act X u-v)).trans
    (mul_le_mul (energy_size hf) h (norm_nonneg _) (by positivity))
  rw [map_sub] at hh
  have hg := norm_sub_le_norm_sub_add_norm_sub (act (aboveFirst H) (act X u))
    (act (aboveFirst H) v) (act X (act (aboveFirst H) u))
  have hj := (norm_sub_le (act (aboveFirst H) v) (act X (act (aboveFirst H) u))).trans
    (add_le_add (low_bound hv hv' hw) ((act_small hx _).trans (low_bound hu hu' hw)))
  exact hg.trans ((add_le_add hh hj).trans_eq (by ring))

end Ribbon
end Kitaev
