module

public import Chiral.FirstThree

/-!
# Composing local unitary comparisons along a Lipschitz path
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}
variable {K U V Q : Op d} {D : Frame d}

variable {C : Op d → Prop} {Z : Op d}

def Joins (C : Op d → Prop) (P Q : Op d) (a : ℝ) :=
  ∃ U : Op d, U ∈ unitary (Op d) ∧ (∀ X, C X → Commute U X) ∧ ‖Q - dress U P‖ ≤ a

theorem Joins.refl (C : Op d → Prop) (P : Op d) : Joins C P P 0 :=
  ⟨1,OneMemClass.one_mem _,fun _ _ => Commute.one_left _,by simp [dress]⟩

theorem Joins.mono (h : Joins C P Q a) (ha : a ≤ b) : Joins C P Q b := by
  obtain ⟨U,hu,hc,he⟩ := h
  exact ⟨U,hu,hc,he.trans ha⟩

theorem Joins.trans (h : Joins C P Q a) (k : Joins C Q Z b) : Joins C P Z (a+b) := by
  obtain ⟨U,hu,hc,he⟩ := h
  obtain ⟨V,hv,hd,hg⟩ := k
  refine ⟨V*U,(unitary _).mul_mem hv hu,fun X hx => (hd X hx).mul_left (hc X hx),?_⟩
  rw [add_comm,show dress (V*U) P = dress V (dress U P) by simp only [dress,star_mul,mul_assoc]]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (dress V Q) _).trans
  rw [← dress_sub,norm_dress hv]
  exact add_le_add hg he

theorem Joins.path {P : ℝ → Op d} (ha : 0 < a)
    (h : ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ 1 → u-t ≤ a →
      Joins C (P t) (P u) (s*(u-t) + b*(u-t)^2))
    (hr : 0 < r) : Joins C (P 0) (P 1) (s+r) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1/a) (b/r))
  obtain ⟨hn,hb'⟩ := max_lt_iff.mp hN
  have hp : 0 < (N:ℝ) := lt_trans (by positivity) hn
  have hd : 1/(N:ℝ) ≤ a := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ ha).mp hn).le)
  have he : b*(1/(N:ℝ))^2 ≤ r*(1/(N:ℝ)) := by
    have hx := (div_lt_iff₀ hr).mp hb'
    field_simp
    linarith
  have ht (i : ℕ) (hi : i ≤ N) : Joins C (P 0) (P (i/N)) ((s+r)*(i/N)) := by
    induction i with
    | zero => simpa using Joins.refl C (P 0)
    | succ i ih =>
      have hn' : ((i+1:ℕ):ℝ) / N ≤ 1 := (div_le_iff₀ hp).mpr
        (by rw [one_mul]; exact_mod_cast hi)
      have hj : ((i+1:ℕ):ℝ) / N - i / N = 1/(N:ℝ) := by push_cast; ring
      have hu := h (i/N) (((i+1:ℕ):ℝ) / N) (by positivity)
        (sub_nonneg.mp (hj.symm ▸ (by positivity : (0:ℝ) ≤ 1/(N:ℝ)))) hn' (hj.trans_le hd)
      apply ((ih (by omega)).trans hu).mono
      rw [hj]
      linarith only [he,congrArg ((s+r) * ·) hj]
  simpa only [div_self hp.ne',mul_one] using ht N le_rfl

end Thermal
end Kitaev
