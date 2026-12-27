module

public import Chiral.SweepFrequency

/-!
# Controlling the entire predecessor projection outside a larger window
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {E S T B F₀ : Op n}

theorem norm_outer (V : Op n) : ‖V * star V‖ = ‖V‖^2 := by
  rw [sq,← norm_star V,← CStarRing.norm_star_mul_self,star_star]

theorem norm_sandwich (h : IsStarProjection S) (E : Op n) :
    ‖dress E S‖ = ‖E*S‖^2 := by
  rw [← norm_outer,star_mul,h.isSelfAdjoint.star_eq,← mul_assoc,mul_assoc E S,
    h.isIdempotentElem.eq,dress]

theorem Enlarges.leak (h : Enlarges S (test F₀ T) B)
    (hs : IsStarProjection S) (ht : IsStarProjection T) (E : Op n) :
    ‖E*B‖^2 ≤ 5*‖E*S‖^2 + 4*‖E*F₀*T‖^2 := by
  have hz := dress_mono E h.cost
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg hz (dress_nonneg E h.proj.nonneg)
  rw [dress_add,dress_smul,dress_smul,test,← dress_chain,norm_sandwich h.proj] at he
  apply he.trans
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_sandwich hs,norm_sandwich ht]
  norm_num

variable {L : ℕ} [NeZero L] {A : Op (Pin L)} {x y κ t b : ℝ} {p : Cell L}
variable {F : ℕ → Op (Pin L)} {w : ℕ → ℝ} {r : ℕ → ℕ} {j : ℕ}

theorem Cover.predecessor (h : Cover A F r w) (E : Op (Pin L)) (hb : 0 ≤ b)
    (hv : ∀ k, k < j → ‖E*F k*pad p (r k)‖ ≤ b) :
    ‖E*sweep (windows F r p) j‖ ≤ 3^j*b := by
  induction j with
  | zero => simpa [sweep] using hb
  | succ j ih =>
    have he := (h.tests.increase p j).leak (h.tests.project p j) (pad_proj p (r j)) E
    have hp := pow_le_pow_left₀ (norm_nonneg _) (ih fun k hk => hv k (by omega)) 2
    have ht := pow_le_pow_left₀ (norm_nonneg _) (hv j (by omega)) 2
    have hh := pow_le_pow_left₀ hb (le_mul_of_one_le_left hb
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := j))) 2
    apply le_of_sq_le_sq (he.trans _) (by positivity)
    rw [pow_succ (3:ℝ) j]
    nlinarith only [hp,ht,hh]

theorem predecessor_leak (g : Gauge L) (x y κ : ℝ) (ht : 0 < t) (r : ℕ)
    (hb : 0 ≤ b) (hv : ∀ k, k < j →
      ‖(1-pad p (radius r j))*modeFilter g x y κ t k*pad p (radius r k)‖ ≤ b) :
    ‖(1-pad p (radius r j))*sweep (windows (modeFilter g x y κ t) (radius r) p) j‖ ≤ 3^j*b :=
  (cover_modes g x y κ r ht).predecessor _ hb hv

end Shell
end Kitaev
