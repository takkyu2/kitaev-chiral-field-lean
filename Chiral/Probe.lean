module

public import Chiral.Envelope

/-!
# Pauli averages on balls and a covering estimate for local commutators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q : Cell L} {s r m n j B : ℕ}
variable {X Y : Obs L} {u v w a b c : ℝ}

def eraseBall (p : Cell L) (B : ℕ) := project (region p B).toList
def probe (p : Cell L) (B : ℕ) := ContinuousLinearMap.id ℂ _ - eraseBall p B

theorem probe_eq (p : Cell L) (B : ℕ) (X : Obs L) : probe p B X = X - eraseBall p B X := rfl

theorem probe_norm (p : Cell L) (B : ℕ) (X : Obs L) : ‖probe p B X‖ ≤ 2*‖X‖ := by
  rw [probe_eq,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add_right (project_spec _ X).2.2.1 _)

theorem probe_outside (h : Local (p,false) s X) (hd : s+B < rad p q)
    (i : Index (Site L)) (hi : i ∈ (region q B).toList) : Commute X (gen i) := by
  have he := region_mem.mp (Finset.mem_toList.mp hi)
  have hh := rad_triangle p i.1.1 q
  rw [rad_symm i.1.1 q] at hh
  exact h i.1 (show s < rad p i.1.1 by omega) _

theorem probe_zero (h : Local (p,false) s X) (hd : s+B < rad p q) : probe q B X = 0 :=
  sub_eq_zero.mpr ((project_spec _ _).2.1 (probe_outside h hd)).symm

theorem erase_union (T : Finset (Cell L)) (B : ℕ) (X : Obs L) :
    ∃ Y : Obs L, (∀ q ∈ T, ∀ i ∈ region q B, Commute Y (gen i)) ∧
      ‖X-Y‖ ≤ ∑ q ∈ T, ‖probe q B X‖ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨X,by simp⟩
  | @insert p T hp ih =>
    obtain ⟨Y,hh,hY⟩ := ih
    refine ⟨eraseBall p B Y,?_,?_⟩
    · intro q hq i hi
      apply (project_spec _ Y).1
      rcases Finset.mem_insert.mp hq with rfl|hk
      · exact Or.inl (Finset.mem_toList.mpr hi)
      exact Or.inr (hh q hk i hi)
    rw [Finset.sum_insert hp,probe_eq]
    apply (norm_sub_le_norm_sub_add_norm_sub X (eraseBall p B X) _).trans
    rw [← map_sub]
    exact add_le_add_right ((project_spec _ _).2.2.1.trans hY) _

theorem probe_cover (T : Finset (Cell L)) (hX : Local (p,false) s X)
    (hc : ∀ q, rad p q ≤ s → ∃ z ∈ T, rad z q ≤ B) (Y : Obs L) :
    ‖bracket X Y‖ ≤ 2*‖X‖*(∑ q ∈ T, ‖probe q B Y‖) := by
  obtain ⟨Z,hh,hz⟩ := erase_union T B Y
  have he : Commute X Z := by
    refine Pauli.disjoint (A := X) (B := Z) (region p s) ?_ ?_
    · intro i hi
      apply hX i.1
      exact lt_of_not_ge (fun h => hi (region_mem.mpr h))
    intro i hi
    obtain ⟨q,hq,ht⟩ := hc i.1.1 (region_mem.mp hi)
    exact hh q hq (dual i) (region_mem.mpr ht)
  have ht : bracket X (Y-Z) = bracket X Y := by
    rw [bracket,mul_sub,sub_mul,he.eq,bracket]; abel
  rw [← ht]
  exact (bracket_le _ _).trans (mul_le_mul_of_nonneg_left hz (by positivity))

end Scale
end Kitaev
