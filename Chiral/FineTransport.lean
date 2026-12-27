module

public import Chiral.FineStep

/-!
# Simultaneous transport of the band and comparison of the Hamiltonian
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

open NormedSpace

theorem scale_bound (ht : 0 ≤ t) (hx : ‖X‖ ≤ b) : ‖t • X‖ ≤ b*t := by
  rw [norm_smul,Real.norm_of_nonneg ht,mul_comm]
  exact mul_le_mul_of_nonneg_right hx ht

theorem Fine.transport (h : Fine b g ε c t) (hd : 4 ≤ Fintype.card d) (hg : 0 < g)
    (hh : H.IsHermitian) (hf : Diagonalizes H F) (hl : low3 H = band F)
    (hv : V.IsHermitian) (hs : g ≤ spacing H)
    (hb : ‖H‖ ≤ b) (hw : ‖V‖ ≤ b) (hu : (2*Real.pi*moment 1)*‖V‖/g ≤ b) :
    let J := generator H F g V
    let U := exp (t • J)
    ‖low3 (H+t • V) - dress U (low3 H)‖ ≤ ε*t ∧
    ‖dress (star U) (H+t • V)-H-t • channel H F g V‖ ≤ c*t := by
  let J := generator H F g V
  have hj : star J = -J := generator_skew H F g hv
  have hu' : star (t • J) = -(t • J) := by rw [star_smul,star_trivial t,hj,smul_neg]
  have hv' := scale_bound h.nonneg hw
  have hj' := scale_bound h.nonneg ((generator_le hh hf hg V).trans hu)
  have hk := hh.add (hv.smul (star_trivial t))
  have he : t • V + bracket H (t • J) = t • channel H F g V := by
    rw [← commutator_equation hh hf,smul_add,bracket,bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  have hgap := h.next_gap hd hg hh hk hs (by rw [add_sub_cancel_left]; exact hv')
  have ho : ‖(1-band F)*(t • V + bracket H (t • J))*band F‖ ≤ 0*t := by
    rw [he,Matrix.mul_smul,Matrix.smul_mul,channel_cross hh hf hg hs,smul_zero,norm_zero,zero_mul]
  obtain ⟨G,hG,hk'⟩ := low3_spec hk
  have hp := step_band hd hh hf hk hG hg hs hgap hu' hb hv' hj' ho h.small
  rw [zero_mul,zero_add] at hp
  have hx := flow_rest hu' hb hv' hj'
  rw [he,flow_dress hu',one_smul] at hx
  dsimp only
  rw [hl,hk']
  exact ⟨hp.trans h.projector,hx.trans h.form⟩

end FinalStep
end Kitaev
