module

public import Chiral.GradFlow
public import Chiral.RealDisk

/-!
# Frequency support and contraction of the real part of the partial exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

open Frequency Matter

theorem phase_value (h : G * B = B) (t : ℝ) : phaseRun G t * B = Frequency.osc 1 t • B := by
  let f := fun z => Frequency.osc (-1) z • (phaseRun G z * B)
  have hf (z : ℝ) : HasDerivAt f 0 z := by
    have he := (osc_deriv (-1) z).smul
      ((hasDerivAt_exp_smul_const (Complex.I • G) z).mul_const B)
    convert he using 1 <;> try rfl
    simp only [mul_assoc,Matrix.smul_mul,h,Matrix.mul_smul,smul_smul,Complex.ofReal_neg,
      Complex.ofReal_one,one_mul,neg_mul,mul_neg,neg_smul]
    module
  have he := is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt)
    (fun z => (hf z).deriv) t 0
  have hz : f 0 = B := by simp only [f,osc_zero,one_smul,phaseRun,Swap.flow_zero,one_mul]
  have hv := congrArg (Frequency.osc 1 t • ·) (he.trans hz)
  unfold f at hv
  rwa [smul_smul,osc_cancel,one_smul] at hv

theorem real_unit (h : B ∈ unitary (Op n)) : (star B)ᵀ ∈ unitary (Op n) := by
  constructor <;> rw [Chart.transpose_star,star_star,← transpose_mul] <;>
    simp only [h.1,h.2,transpose_one]

theorem masker_bound [Nonempty n] (hg : star G = G) : ‖masker G‖ ≤ 1 := by
  have hu := phaseRun_unit hg (-(Real.pi/2))
  rw [masker,evenPart,norm_smul,norm_inv]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
  rw [unit_norm hu,unit_norm (real_unit hu)]
  norm_num

theorem masker_zero (he : G*B = B) (hr : (star B)ᵀ = B) : masker G * B = 0 := by
  have hh := phase_value he (-(Real.pi/2))
  have hv : Frequency.osc 1 (-(Real.pi/2)) = -Complex.I := by
    rw [Frequency.osc,mul_one,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_mul_I,
      ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_two,Real.sin_pi_div_two,
      Complex.ofReal_zero,Complex.ofReal_one,one_mul,zero_add,Complex.inv_I]
  rw [hv] at hh
  have hq := congrArg (fun A : Op n => (star A)ᵀ) hh
  simp only [star_mul,transpose_mul,hr,star_smul,transpose_smul,star_neg,Complex.star_def,
    Complex.conj_I,neg_neg] at hq
  rw [masker,evenPart,Matrix.smul_mul,add_mul,hh,hq,neg_smul,neg_add_cancel,smul_zero]

theorem masker_disk (c : Chart G) (hg : Gᵀ = -G) {t : ℝ} (ht : 0 < t) :
    let A := masker (hard (c.eval (Shell.mask (2*t))) 1)
    A * diskOp c t = A := by
  have he := (soft_disk c hg (show 0 < 2*t by positivity) (u := t) (by linarith)).1
  have hv : hard (c.eval (Shell.mask (2*t))) 1 * (1-diskOp c t) = 1-diskOp c t := by
    have hh : (1-hard (c.eval (Shell.mask (2*t))) 1)*(1-diskOp c t) = 0 := by
      rw [mul_sub,mul_one]
      exact sub_eq_zero.mpr he.symm
    rwa [sub_mul,one_mul,sub_eq_zero,eq_comm] at hh
  have hh := masker_zero hv (by rw [star_sub,star_one,(disk_proj _ _).isSelfAdjoint.star_eq,
    transpose_sub,transpose_one,disk_real _ hg])
  rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at hh

end Soft
end Kitaev
