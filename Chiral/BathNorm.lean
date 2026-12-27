module

public import Chiral.SpinChannels

/-!
# The weighted norm on a single cyclic channel
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

/-- Signed bond channels and the decomposition into a common axis and
    the direction orthogonal to that axis. -/
inductive Profile
  | signed (minus : Bool)
  | radial (transverse : Bool)

variable {s : Profile} {p q r : ℝ → ℝ}

def window (s : Profile) (x : ℝ) : ℝ :=
  match s with
  | .signed b => density b x
  | .radial b => if b then 1-x^2 else 1

def weightAt (s : Profile) (k : Cell L) : ℝ :=
  if amplitude k ≠ 0 then window s (energyFrac k) else 0

def integrate (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) : ℝ :=
  meanCell (fun k : Cell L => p (energyFrac k) * q (energyFrac k) * weightAt s k)

theorem signed_eq (L : ℕ) [NeZero L] (s : Bool) (p q : ℝ → ℝ) :
    product L s p q = integrate L (.signed s) p q := rfl

theorem window_mem (s : Profile) (k : Cell L) : window s (energyFrac k) ∈ Set.Icc (0:ℝ) 1 := by
  cases s with
  | signed b =>
    cases b <;> simp only [window,density,Bool.false_eq_true,ite_true,ite_false,Set.mem_Icc] <;>
      constructor <;> linarith [(frac_mem k).1,(frac_mem k).2]
  | radial b =>
    cases b <;> simp only [window,Bool.false_eq_true,ite_false,ite_true,Set.mem_Icc] <;>
      constructor <;> linarith [sq_nonneg (energyFrac k),pow_le_one₀ (frac_mem k).1 (frac_mem k).2 (n := 2)]

theorem mass_bound (s : Profile) (k : Cell L) : weightAt s k ∈ Set.Icc (0:ℝ) 1 := by
  unfold weightAt
  split
  · exact window_mem s k
  exact ⟨le_rfl,zero_le_one⟩

theorem prod_add (L : ℕ) [NeZero L] (s : Profile) (p q r : ℝ → ℝ) :
    integrate L s (p+q) r = integrate L s p r + integrate L s q r := by
  simp only [integrate,Pi.add_apply,add_mul,mean_add]

theorem prod_sub (L : ℕ) [NeZero L] (s : Profile) (p q r : ℝ → ℝ) :
    integrate L s (p-q) r = integrate L s p r - integrate L s q r := by
  simp only [integrate,Pi.sub_apply,sub_mul,mean_sub]

theorem prod_scale (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) (c : ℝ) :
    integrate L s (c • p) q = c * integrate L s p q := by
  simp only [integrate,Pi.smul_apply,smul_eq_mul,mul_assoc,mean_scale]

theorem prod_symm (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) :
    integrate L s p q = integrate L s q p := by
  simp only [integrate,mul_comm (p _) (q _)]

theorem prod_add' (L : ℕ) [NeZero L] (s : Profile) (p q r : ℝ → ℝ) :
    integrate L s p (q+r) = integrate L s p q + integrate L s p r := by
  rw [prod_symm,prod_add,prod_symm L s q,prod_symm L s r]

theorem prod_sub' (L : ℕ) [NeZero L] (s : Profile) (p q r : ℝ → ℝ) :
    integrate L s p (q-r) = integrate L s p q - integrate L s p r := by
  rw [prod_symm,prod_sub,prod_symm L s q,prod_symm L s r]

theorem prod_scale' (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) (c : ℝ) :
    integrate L s p (c • q) = c * integrate L s p q := by
  rw [prod_symm,prod_scale,prod_symm L s q]

theorem prod_nonneg (L : ℕ) [NeZero L] (s : Profile) (p : ℝ → ℝ) :
    0 ≤ integrate L s p p := mean_nn fun k => mul_nonneg (mul_self_nonneg _) (mass_bound s k).1

def size (L : ℕ) [NeZero L] (s : Profile) (p : ℝ → ℝ) := Real.sqrt (integrate L s p p)

theorem size_nn (L : ℕ) [NeZero L] (s : Profile) (p : ℝ → ℝ) : 0 ≤ size L s p := Real.sqrt_nonneg _

theorem size_sq (L : ℕ) [NeZero L] (s : Profile) (p : ℝ → ℝ) :
    size L s p ^ 2 = integrate L s p p := Real.sq_sqrt (prod_nonneg _ _ _)

theorem prod_cs (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) :
    |integrate L s p q| ≤ size L s p * size L s q := by
  have hh (t : ℝ) : 0 ≤ integrate L s p p * (t*t) + 2*integrate L s p q*t + integrate L s q q := by
    have h := prod_nonneg L s (t • p + q)
    simp only [prod_add,prod_add',prod_scale,prod_scale'] at h
    rw [prod_symm L s q p] at h
    linarith
  have he := discrim_le_zero hh
  unfold discrim at he
  apply le_of_sq_le_sq _ (mul_nonneg (size_nn _ _ _) (size_nn _ _ _))
  rw [sq_abs,mul_pow,size_sq,size_sq]
  linarith

theorem size_add (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) :
    size L s (p+q) ≤ size L s p + size L s q := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nn _ _ _) (size_nn _ _ _))
  rw [size_sq,prod_add,prod_add',prod_add',prod_symm L s q p]
  nlinarith only [size_sq L s p,size_sq L s q,(abs_le.mp (prod_cs L s p q)).2]

theorem size_scale (L : ℕ) [NeZero L] (s : Profile) (p : ℝ → ℝ) (c : ℝ) :
    size L s (c • p) = |c| * size L s p := by
  rw [size,prod_scale,prod_scale',← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem size_neg (L : ℕ) [NeZero L] (s : Profile) (p : ℝ → ℝ) :
    size L s (-p) = size L s p := by simpa using size_scale L s p (-1)

end Bath

end Defect
end Kitaev
