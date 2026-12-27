module

public import Chiral.FilterProfile

/-!
# Moment norms for arbitrary finite sums of interaction layers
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

/-- All powers use one and the same decomposition. No fixed spatial cutoff. -/
def Rapid (A : Obs L) (f : ℕ → ℝ) : Prop :=
  ∃ (α : Type) (T : Finset α) (X : α → Obs L) (R : α → ℕ) (w : α → ℝ),
    A = ∑ j ∈ T, X j ∧
    (∀ j ∈ T, Layer (X j) (R j) (w j)) ∧
    ∀ p, ∑ j ∈ T, w j * ((R j:ℝ)+1)^p ≤ f p

theorem Rapid.nonneg (h : Rapid A f) (p : ℕ) : 0 ≤ f p := by
  obtain ⟨α,T,X,R,w,_,hh,hb⟩ := h
  exact (Finset.sum_nonneg (fun j hj => mul_nonneg (hh j hj).nonneg (by positivity))).trans (hb p)

theorem Rapid.mono (h : Rapid A f) (hh : ∀ p, f p ≤ g₁ p) : Rapid A g₁ := by
  obtain ⟨α,T,X,R,w,he,hl,hb⟩ := h
  exact ⟨α,T,X,R,w,he,hl,fun p => (hb p).trans (hh p)⟩

theorem Layer.rapid (h : Layer A r b) : Rapid A (fun p => b * ((r:ℝ)+1)^p) :=
  ⟨Unit,Finset.univ,fun _ => A,fun _ => r,fun _ => b,by simp,fun _ _ => h,by simp⟩

theorem Rapid.norm (h : Rapid A f) : ‖A‖ ≤ (L:ℝ)^2 * f 0 := by
  obtain ⟨α,T,X,R,w,rfl,hl,hb⟩ := h
  have hw := hb 0
  simp only [pow_zero,mul_one] at hw
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => (hl j hj).norm)

theorem Rapid.add (h : Rapid A f) (k : Rapid B g₁) : Rapid (A+B) (fun p => f p + g₁ p) := by
  obtain ⟨α,T,X,R,w,rfl,hl,hb⟩ := h
  obtain ⟨β,S,Y,U,z,rfl,hm,hc⟩ := k
  refine ⟨α ⊕ β,T.disjSum S,Sum.elim X Y,Sum.elim R U,Sum.elim w z,?_,?_,?_⟩
  · rw [Finset.sum_disjSum]; rfl
  · intro j hj
    rcases Finset.mem_disjSum.mp hj with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact hl i hi
    exact hm i hi
  intro p
  rw [Finset.sum_disjSum]
  exact add_le_add (hb p) (hc p)

theorem Layer.cscale (h : Layer A r b) (z : ℂ) : Layer (z • A) r (‖z‖*b) := by
  obtain ⟨X,rfl,hx⟩ := h
  refine ⟨fun p => z • X p,Finset.smul_sum,fun p => ?_⟩
  exact ⟨fun _ hj a => ((hx p).loc _ hj a).smul_left _,by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hx p).size (norm_nonneg _)⟩

theorem Rapid.cscale (h : Rapid A f) (z : ℂ) : Rapid (z • A) (fun p => ‖z‖ * f p) := by
  obtain ⟨α,T,X,R,w,rfl,hl,hb⟩ := h
  refine ⟨α,T,fun j => z • X j,R,fun j => ‖z‖ * w j,Finset.smul_sum,
    fun j hj => (hl j hj).cscale z,fun p => ?_⟩
  simpa only [Finset.mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (hb p) (norm_nonneg z)

theorem Rapid.scale (h : Rapid A f) (z : ℝ) : Rapid (z • A) (fun p => |z| * f p) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.coe_smul] using h.cscale (z:ℂ)

theorem Rapid.neg (h : Rapid A f) : Rapid (-A) f := by
  simpa using h.cscale (-1)

theorem Rapid.sub (h : Rapid A f) (k : Rapid B g₁) : Rapid (A-B) (fun p => f p + g₁ p) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end Propagation
end Kitaev
