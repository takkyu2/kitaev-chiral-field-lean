module

public import Chiral.RibbonVector

/-!
# Phases for a self-adjoint strip transfer
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}
variable {u t : Ket d} {z : ℂ}

omit [DecidableEq d] in
theorem positive_root (u : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z^2*u = (‖u‖:ℂ) := by
  by_cases h : u = 0
  · exact ⟨1,by simp,by simp [h]⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((‖u‖:ℂ)/u) (show 0 < 2 by decide)
  refine ⟨z,?_,by rw [hz,div_mul_cancel₀ _ h]⟩
  have he := congrArg norm hz
  rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr h)] at he
  nlinarith [norm_nonneg z]

omit [DecidableEq d] in
theorem conjugate_times (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm,Complex.mul_conj',hz]
  norm_num

omit [DecidableEq d] in
theorem inner_re_swap (u v : Ket d) : (inner ℂ u v).re = (inner ℂ v u).re := by
  rw [← inner_conj_symm,Complex.conj_re]

omit [DecidableEq d] in
theorem close_value (hv : ‖v‖ = 1) (he : ‖u-v‖ ≤ ε) :
    1-ε ≤ (inner ℂ v u).re := by
  have hh := (Complex.re_le_norm (inner ℂ v (v-u))).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right,inner_self_eq_norm_sq_to_K,Complex.sub_re,hv,
    one_mul,norm_sub_rev] at hh
  norm_num at hh
  linarith

omit [DecidableEq d] in
theorem norm_deficit (hv : ‖v‖ = 1) (hu : ‖u‖ ≤ 1)
    (he : 1-δ ≤ (inner ℂ v u).re) (hs : 2*δ ≤ ε^2) (hε : 0 ≤ ε) : ‖u-v‖ ≤ ε := by
  apply le_of_sq_le_sq _ hε
  rw [norm_sub_sq (𝕜 := ℂ),hv]
  change ‖u‖^2 - 2 * (inner ℂ u v).re + 1^2 ≤ _
  rw [inner_re_swap]
  nlinarith [norm_nonneg u]

def herm (X : Op d) := ((2:ℂ)⁻¹) • (X + star X)

omit [Fintype d] [DecidableEq d] in
theorem herm_star (X : Op d) : star (herm X) = herm X := by
  simp [herm,star_smul,add_comm]

theorem herm_size (X : Op d) : ‖herm X‖ ≤ ‖X‖ := by
  rw [herm,norm_smul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hh := norm_add_le X (star X)
  rw [norm_star] at hh
  linarith

theorem herm_mean (X : Op d) (u v : Ket d) :
    (inner ℂ v (act (herm X) u)).re =
      2⁻¹ * ((inner ℂ v (act X u)).re + (inner ℂ u (act X v)).re) := by
  rw [herm,act_smul,inner_smul_right,act_add,inner_add_right,← act_adj,
    ← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_inv,Complex.re_ofReal_mul,
    Complex.add_re,inner_re_swap (act X v)]

theorem phase_value (hz : ‖z‖ = 1) (h : z^2 * inner ℂ u (act X v) = (‖inner ℂ u (act X v)‖:ℂ)) :
    (inner ℂ (z • v) (act (herm (z • X)) u)).re =
      2⁻¹ * ((inner ℂ v (act X u)).re + ‖inner ℂ u (act X v)‖) := by
  rw [herm_mean,act_smul,act_smul,map_smul,inner_smul_left,
    inner_smul_right,inner_smul_right,inner_smul_right,← mul_assoc,
    conjugate_times hz,one_mul,← mul_assoc,← sq,h,Complex.ofReal_re]

variable {η : ℝ}

theorem transfer_pair (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ‖X‖ ≤ 1) (he : ‖act X u-v‖ ≤ η)
    (hr : 1-δ ≤ ‖inner ℂ u (act X v)‖) (hs : η+δ ≤ ε^2) (hε : 0 ≤ ε) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖act (herm (z • X)) u-z • v‖ ≤ ε ∧
      ‖act (herm (z • X)) (z • v)-u‖ ≤ ε := by
  obtain ⟨z,hz,h⟩ := positive_root (inner ℂ u (act X v))
  let Z := herm (z • X)
  have hZ : ‖Z‖ ≤ 1 := (herm_size _).trans (by rwa [norm_smul,hz,one_mul])
  have hv' : ‖z • v‖ = 1 := by rw [norm_smul,hz,hv,one_mul]
  have hf : 1-ε^2/2 ≤ (inner ℂ (z • v) (act Z u)).re := by
    rw [phase_value hz h]
    linarith [close_value hv he]
  refine ⟨z,hz,norm_deficit hv' ((act_small hZ u).trans hu.le) hf (by linarith) hε,
    norm_deficit hu ((act_small hZ _).trans hv'.le) ?_ (show 2*(ε^2/2) ≤ ε^2 by linarith) hε⟩
  rwa [inner_re_swap u,act_adj,herm_star]

end Ribbon
end Kitaev
