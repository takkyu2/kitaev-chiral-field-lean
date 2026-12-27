module

public import Chiral.ShellPrice

/-!
# Exact frequency support of arbitrary nested predecessors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {F S T B : Op n}

theorem Enlarges.fixes (h : Enlarges S T B) (hf : star F = F) (hs : F*S = S)
    (ht : F*T = T) (hp : IsStarProjection S) (hn : 0 ≤ T) : F*B = B := by
  have hu := congrArg star hs
  have hv := congrArg star ht
  rw [star_mul,hf,hp.isSelfAdjoint.star_eq] at hu
  rw [star_mul,hf,hn.isSelfAdjoint.star_eq] at hv
  have he := annihilate h.proj.nonneg h.cost (Z := F-1) (by
    rw [add_mul,Matrix.smul_mul,Matrix.smul_mul,mul_sub,mul_sub,hu,hv,mul_one,mul_one,
      sub_self,sub_self,smul_zero,smul_zero,add_zero])
  rw [mul_sub,mul_one,sub_eq_zero] at he
  have hh := congrArg star he
  rwa [star_mul,hf,h.proj.isSelfAdjoint.star_eq] at hh

variable {L : ℕ} [NeZero L] {p : Cell L} {A : Op (Pin L)} {r : ℕ → ℕ}
variable {F : ℕ → Op (Pin L)} {w : ℕ → ℝ} {t : ℝ} {j k : ℕ}

theorem Cover.earlier (h : Cover A F r w) (hf : star (F j) = F j)
    (ht : ∀ l, l < j → F j * F l = F l) (hk : k ≤ j) (p : Cell L) :
    F j * sweep (windows F r p) k = sweep (windows F r p) k := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    apply (h.tests.increase p k).fixes hf (ih (by omega)) _ (h.tests.project p k)
      (h.tests p k).1
    rw [windows,test,dress,← mul_assoc,← mul_assoc,ht k hk]

theorem threshold_antitone (ht : 0 < t) : Antitone (threshold t) := by
  intro i j hij
  unfold threshold
  exact div_le_div_of_nonneg_left ht.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

theorem threshold_gap (ht : 0 < t) (hk : k < j) : 2*threshold t j ≤ threshold t k := by
  have hv : 2*threshold t (k+1) ≤ threshold t k := by
    rw [threshold,threshold,pow_succ]
    field_simp
    linarith
  exact (mul_le_mul_of_nonneg_left (threshold_antitone ht hk) (by norm_num)).trans hv

theorem mask_pair (c : Chart B) {s : ℝ} (ht : 0 < t) (hs : 2*t ≤ s) :
    c.eval (mask t) * c.eval (mask s) = c.eval (mask s) := by
  rw [c.mul_eval]
  congr 1
  funext u
  by_cases hu : u ≤ s
  · rw [mask_zero (show 0 < s by linarith) hu,mul_zero]
  rw [mask_one ht (by linarith : 2*t ≤ u),one_mul]

theorem earlier_modes (g : Gauge L) (x y κ : ℝ) (ht : 0 < t) (p : Cell L) (r j : ℕ) :
    let F := modeFilter g x y κ t
    F j * sweep (windows F (radius r) p) j = sweep (windows F (radius r) p) j :=
  (cover_modes g x y κ r ht).earlier (Chart.star_eval _ _)
    (fun _ h => mask_pair _ (threshold_pos ht j) (threshold_gap ht h)) le_rfl p

end Shell
end Kitaev
