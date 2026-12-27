module

public import Chiral.RowBandwidth

/-!
# Spectral division of an operator annihilating all states below a specified threshold
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H K X Y R Z : Op d} {a b t w : ℝ} {n i : ℕ}

def Kills (H : Op d) (t : ℝ) (X : Op d) :=
  ∀ (v : d → ℂ) (r : ℝ), r ≤ t → H *ᵥ v = r • v → X *ᵥ v = 0

omit [DecidableEq d] in
theorem Kills.mul (h : Kills H t X) {Z : Op d} {r : ℝ} (hr : r ≤ t)
    (hz : H * Z = r • Z) : X * Z = 0 := by
  ext i j
  have he : H *ᵥ (fun l => Z l j) = r • (fun l => Z l j) :=
    funext fun l => congrFun (congrFun hz l) j
  exact congrFun (h _ r hr he) i

theorem Kills.shift (h : Kills H (b+t) X) : Kills (H-b • (1:Op d)) t X := by
  intro v r hr hv
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,sub_eq_iff_eq_add'] at hv
  exact h v (b+r) (by linarith) (hv.trans (add_smul _ _ _).symm)

theorem Chart.columns (c : Chart H) (j : d) :
    H *ᵥ (fun l => c.U l j) = c.v j • (fun l => c.U l j) := by
  have hh : H*c.U = c.U * rd c.v := by
    conv_lhs => lhs; rw [c.eq]
    rw [dress,mul_assoc,c.ok.1,mul_one]
  funext i
  change (H*c.U) i j = c.v j • c.U i j
  rw [hh,rd,mul_diagonal,Complex.real_smul,mul_comm]

theorem Kills.eval (h : Kills H t X) (c : Chart H) {f : ℝ → ℝ}
    (hf : ∀ z, t < z → f z = 1) : X * c.eval f = X := by
  have hh : X * c.U * rd (fun j => f (c.v j)) = X * c.U := by
    ext i j
    rw [rd,mul_diagonal]
    rcases le_or_gt (c.v j) t with he|he
    · have hu : (X*c.U) i j = 0 := congrFun (h _ _ he (c.columns j)) i
      rw [hu,zero_mul]
    rw [hf _ he,Complex.ofReal_one,mul_one]
  rw [Chart.eval,dress,← mul_assoc,← mul_assoc,hh,mul_assoc,c.ok.2,mul_one]

def outsideInv (t : ℝ) (m : ℕ) (r : ℝ) := if t < r then (r⁻¹)^m else 0

theorem Kills.divide [Nonempty d] (h : Kills H t X) (hh : star H = H)
    (ht : 0 < t) (m : ℕ) :
    ∃ R, X = R * H^m ∧ ‖R‖ ≤ ‖X‖ * (t⁻¹)^m := by
  let c := chart hh
  refine ⟨X * c.eval (outsideInv t m),?_,?_⟩
  · rw [mul_assoc,c.eval_pow,c.mul_eval]
    exact (h.eval c (fun z hz => by
      rw [outsideInv,ite_eq_left hz,← mul_pow,inv_mul_cancel₀ (ht.trans hz).ne',one_pow])).symm
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply c.norm_eval (by positivity)
  intro i
  unfold outsideInv
  split
  next he =>
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (ht.trans he).le) _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (ht.trans he).le) (by simpa only [one_div] using one_div_le_one_div_of_le ht he.le) _
  rw [abs_zero]; positivity

end Shell
end Kitaev
