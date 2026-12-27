module

public import Chiral.SplitBand
public import Chiral.TravelProduct

/-!
# Contractive local generators for both parts of the frequency partition
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {B D U V G : Op n} {t : ℝ}

theorem contraction [Nonempty n] (h : 0 ≤ D) (hd : D ≤ 1) : ‖D‖ ≤ 1 :=
  (CStarAlgebra.norm_le_norm_of_le_of_nonneg hd h).trans_eq norm_one

omit [DecidableEq n] in
theorem hard_mono (hb : star B = B) (h : U ≤ V) : hard B U ≤ hard B V :=
  add_le_add (compress_mono h (show B.IsHermitian from hb))
    (compress_mono h (show (Bᵀ).IsHermitian from
      (show star Bᵀ = Bᵀ by rw [Chart.transpose_star,hb])))

theorem hard_norm [Nonempty n] (hb : star B = B) (hs : 0 ≤ soft B)
    (hd : 0 ≤ D) (hu : D ≤ 1) : ‖hard B D‖ ≤ 1 := by
  apply contraction
  · simpa [hard] using hard_mono hb hd
  exact (hard_mono hb hu).trans (sub_nonneg.mp hs)

def avg (A B : Op n) := (2:ℝ)⁻¹ • (A+B)

theorem avg_bound {u : ℝ} (h : ‖U‖ ≤ u) (h' : ‖V‖ ≤ u) : ‖avg U V‖ ≤ u := by
  rw [avg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  linarith only [norm_add_le U V,h,h']

omit [Fintype n] [DecidableEq n] in
theorem avg_self (A : Op n) : avg A A = A := by
  rw [avg,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

def blend (U V D : Op n) := avg (U*D*V) (V*D*U)

omit [DecidableEq n] in
theorem blend_star (hu : star U = U) (hv : star V = V) (hd : star D = D) :
    star (blend U V D) = blend U V D := by
  simp only [blend,avg,star_smul,star_trivial,star_add,star_mul,hu,hv,hd,mul_assoc]
  rw [add_comm]

omit [DecidableEq n] in
theorem blend_symm (hu : Uᵀ = U) (hv : Vᵀ = V) (hd : Dᵀ = D) :
    (blend U V D)ᵀ = blend U V D := by
  simp only [blend,avg,Matrix.transpose_smul,transpose_add,transpose_mul,hu,hv,hd,mul_assoc]
  rw [add_comm]

theorem blend_full (hu : star U = U) (hv : star V = V) (he : V*U = U) :
    blend U V 1 = U := by
  have hh := congrArg star he
  rw [star_mul,hu,hv] at hh
  rw [blend,mul_one,mul_one,hh,he,avg_self]

variable {L : ℕ} [NeZero L] {p : Cell L} {s r l m j w k : ℕ}
variable {A B E F : Op (Pin L)} {a b t : ℝ}

theorem Travel.avg (h : Travel p r w a A B) (q : Travel p r w a E F) :
    Travel p r w a (Shell.avg A E) (Shell.avg B F) := by
  refine ⟨h.nn,avg_bound h.src q.src,avg_bound h.dst q.dst,?_,?_⟩
  · intro l hl
    have hv := avg_bound (h.near l hl) (q.near _ hl)
    rwa [Shell.avg,← mul_add,← add_sub_add_comm,← Matrix.mul_smul,smul_sub] at hv
  intro l hl
  have hv := avg_bound (h.far l hl) (q.far _ hl)
  rwa [Shell.avg,← add_mul,← mul_add,← Matrix.smul_mul,← Matrix.mul_smul] at hv

end Shell
end Kitaev
