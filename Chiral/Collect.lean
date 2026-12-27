module

public import Chiral.Rapid
public import Chiral.BallParts

/-!
# Summing the localized differences at every center
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

open Real
variable {v g b : ℝ} {F : Frame (Space L)}

variable {f g₁ : ℕ → ℝ} {a c : ℝ}

def collect (f : ℕ → ℝ) (p : ℕ) := 2^p * (f p + 2*f (p+1))

theorem profile_sum (X : Cell L → Obs L) (hX : ∀ q, Profile (q,false) (X q) f) :
    Rapid (∑ q, X q) (collect f) := by
  let Y (j : ℕ) (q : Cell L) := part (q,false) (X q) j
  let R (j : ℕ) : ℕ := 2^j
  have hf (p) : 0 ≤ f p := (norm_nonneg _).trans (hX 0 p).1
  refine ⟨ℕ,Finset.range (L+1),fun j => ∑ q, Y j q,R,fun j => ‖Y j‖,?_,?_,?_⟩
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun q _ => (part_sum (q,false) (X q)).symm)
  · exact fun j _ => ⟨Y j,rfl,fun q => ⟨part_local _ _ _,norm_le_pi_norm _ _⟩⟩
  intro p
  have h0 : ‖Y 0‖ ≤ f p := by
    exact (pi_norm_le_iff_of_nonneg (hf _)).mpr fun q =>
      (cut_spec (q,false) 1 (X q)).2.2.1.trans (hX q p).1
  have hz : ‖Y 0‖ * ((R 0:ℝ)+1)^p ≤ f p * 2^p := by
    simpa [R,one_add_one_eq_two] using mul_le_mul_of_nonneg_right h0
      (by positivity : (0:ℝ) ≤ 2^p)
  have hn (n : ℕ) : ‖Y (n+1)‖ * ((R (n+1):ℝ)+1)^p ≤
      2^p * f (p+1) * ((1:ℝ)/2)^n := by
    have hh := hf (p+1)
    simp only [R,Nat.cast_pow,Nat.cast_ofNat]
    rw [← le_div_iff₀ (by positivity : (0:ℝ) < (2^(n+1)+1)^p)]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro q
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (2^(n+1)+1)^p)]
    exact (hX q).part_bound _ _
  rw [Finset.sum_range_succ']
  apply (add_le_add (Finset.sum_le_sum fun n _ => hn n) hz).trans
  rw [← Finset.mul_sum]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (half_sum L)
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2^p) (hf (p+1)))) _).trans_eq
  unfold collect; ring

theorem act_sum {d α : Type} [Fintype d] [DecidableEq d] (H : Op d) (U : Frame d)
    (k : ℝ → ℝ) (T : Finset α) (X : α → Op d) :
    act H U k (∑ q ∈ T, X q) = ∑ q ∈ T, act H U k (X q) := by
  simp only [act,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm (s := T)]

theorem Layer.channel (ha : A.IsHermitian) (hv : Speed A 1 v) (ht : Diagonalizes A F)
    (hg : 0 < g) (h : Layer V s b) :
    Rapid (channel A F g V) (fun p => collect (filterCost v g s 0) p * b) := by
  obtain ⟨X,rfl,hX⟩ := h
  rw [Frequency.channel,act_sum]
  exact (profile_sum _ (fun q => (hX q).channel ha hv ht hg)).mono fun p =>
    le_of_eq (by unfold collect; ring)

theorem Layer.generator (ha : A.IsHermitian) (hv : Speed A 1 v) (ht : Diagonalizes A F)
    (hg : 0 < g) (h : Layer V s b) :
    Rapid (generator A F g V) (fun p => collect (filterCost v g s 1) p * b) := by
  obtain ⟨X,rfl,hX⟩ := h
  rw [Frequency.generator,act_sum]
  exact (profile_sum _ (fun q => (hX q).generator ha hv ht hg)).mono fun p =>
    le_of_eq (by unfold collect; ring)

end Propagation
end Kitaev
