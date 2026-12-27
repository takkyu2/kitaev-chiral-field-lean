module

public import Chiral.Growth

/-!
# Comparison of unitary-twisted Hermitian pencils by dyadic factorization
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FluxBound
open scoped MatrixOrder
open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def radial (V : Op ι) (n : ℕ) (z : ℂ) := z ^ n • (1 : Op ι) - V ^ n

def offCircle (V : Op ι) (n : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → IsUnit (radial V n z)

variable {V R S : Op ι} {n : ℕ}

theorem half_turn (hn : 0 < n) : ∃ u : ℂ, ‖u‖ = 1 ∧ u^n = -1 := by
  refine ⟨Complex.exp (((π / n : ℝ) : ℂ) * Complex.I),Complex.norm_exp_ofReal_mul_I _,?_⟩
  rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp

theorem radial_double (V : Op ι) {u : ℂ} (hur : u^n = -1) (z : ℂ) :
    radial V (n*2) z = radial V n z * (-radial V n (u*z)) := by
  unfold radial
  rw [mul_pow,hur,neg_one_mul,neg_smul,neg_sub,sub_neg_eq_add,pow_mul,pow_mul]
  simp only [sq,sub_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
  abel

theorem radial_circ (hv : offCircle V n) {u : ℂ} (hu : ‖u‖ = 1) :
    Circ (fun z => ld (radial V n (u*z))) := by
  have hc : Continuous (fun z : ℂ => (radial V n (u*z)).det) := by
    apply Continuous.matrix_det
    unfold radial
    fun_prop
  intro z hz
  have hh : ‖u*z‖ = 1 := by rw [norm_mul,hu,one_mul]; simpa [Metric.mem_sphere] using hz
  exact (hc.continuousAt.norm.log
    (norm_ne_zero_iff.mpr (det_unit (hv _ hh)).ne_zero)).continuousWithinAt

theorem rad_circ (hv : offCircle V n) :
    Circ (fun z => ld (radial V n z)) := by
  simpa using radial_circ hv (u := 1) norm_one

theorem ld_neg (A : Op ι) : ld (-A) = ld A := by simp [ld,det_neg]

theorem radial_average (hv : offCircle V 1) (k : ℕ) :
    offCircle V (2^k) ∧
      av (fun z => ld (radial V (2^k) z)) =
        (2:ℝ)^k * av (fun z => ld (radial V 1 z)) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    obtain ⟨u,hu,hr⟩ := half_turn (show 0 < 2^k by positivity)
    have hu' (z : ℂ) (hz : ‖z‖ = 1) : ‖u*z‖ = 1 := by rw [norm_mul,hu,hz,one_mul]
    rw [pow_succ,pow_succ]
    constructor
    · intro z hz
      rw [radial_double _ hr]
      exact (ih.1 z hz).mul (ih.1 _ (hu' z hz)).neg
    calc
      _ = av (fun z => ld (radial V (2^k) z) + ld (radial V (2^k) (u*z))) := by
        apply av_congr
        intro z hz
        rw [radial_double _ hr, ld_mul (ih.1 z hz) (ih.1 _ (hu' z hz)).neg,ld_neg]
      _ = _ := by
        rw [av_add (rad_circ ih.1) (radial_circ ih.1 hu),
          av_rotate (fun z => ld (radial V (2^k) z)) hu,ih.2]
        ring

/-- The finite doubling errors are independent of the exponent. -/
theorem dyadic_le (hv : offCircle V 1) (hR : 1 ≤ R) (hS : S ≤ 1) (hp : S.PosDef)
    (hi : R*S = 1) (hvR : star V * V ≤ R) :
    2 * av (fun z => ld (radial V 1 z)) ≤ ld R := by
  by_contra! h
  let a := 2 * av (fun z => ld (radial V 1 z)) - ld R
  let C := (Fintype.card ι : ℝ) * log 2
  have ha : 0 < a := sub_pos.mpr h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((C+C) / a) (by norm_num : (1 : ℝ) < 2)
  have hl := (div_lt_iff₀ ha).mp hk
  obtain ⟨hd,he⟩ := radial_average hv k
  have hu (z : ℂ) (hz : ‖z‖ = 1) :
      2 * ld (radial V (2^k) z) ≤ C + volumeLog (V^(2^k)) :=
    ld_boundary (scalar_unitary (by rw [norm_pow,hz,one_pow])) (hd z hz)
  have hb := av_mono ((rad_circ hd).const_mul 2) (circ_const _) hu
  rw [av_mul,he,av_const] at hb
  have hc := volume_growth hR hS hp hi hvR (2^k)
  push_cast at hc
  unfold a C at *
  linarith only [hl,hb,hc]

end FluxBound
end Kitaev
