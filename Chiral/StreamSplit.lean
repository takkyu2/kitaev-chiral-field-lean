module

public import Chiral.LocalStream

/-!
# Splitting local streams by a fixed Pauli key
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

open Pauli

abbrev Key := Index Strip

def key (T : Tower Q) (n : ℕ) (i : Key) : Index (Site (T.L n)) :=
  ((T.view n).site i.1,i.2)

def Covered (A : Stream T) (S : Finset Key) :=
  ∀ᶠ n in cofinal, ∀ j : Index (Site (T.L n)),
    (∀ i ∈ S, key T n i ≠ j) → Commute (A n) (gen j)

def Budget (A : Stream T) := ∃ b : ℝ, ∀ᶠ n in cofinal, ‖A n‖ ≤ b

def evenPart (A : Stream T) (i : Key) : Stream T :=
  fun n => A n + swap (key T n i) (A n)
def oddPart (A : Stream T) (i : Key) : Stream T :=
  fun n => gen (dual (key T n i)) * (A n - swap (key T n i) (A n))

theorem Budget.split (h : Budget A) (i : Key) :
    Budget (evenPart A i) ∧ Budget (oddPart A i) := by
  obtain ⟨c,hc⟩ := h
  have he : ∀ᶠ n in cofinal, ‖swap (key T n i) (A n)‖ ≤ c := by
    filter_upwards [hc] with n hn
    apply (norm_mul_le _ _).trans
    rw [gen_norm,mul_one]
    apply (norm_mul_le _ _).trans
    rwa [gen_norm,one_mul]
  constructor
  · refine ⟨c+c,?_⟩
    filter_upwards [hc,he] with n hn hh
    exact (norm_add_le _ _).trans (add_le_add hn hh)
  refine ⟨c+c,?_⟩
  filter_upwards [hc,he] with n hn hh
  apply (norm_mul_le _ _).trans
  rw [gen_norm,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add hn hh)

theorem Covered.split {S : Finset Key} {i : Key} (h : Covered A (insert i S)) :
    Covered (evenPart A i) S ∧ Covered (oddPart A i) S := by
  constructor
  · filter_upwards [h] with n hn
    intro j hj
    by_cases he : key T n i = j
    · subst j; exact swap_sum _ _
    have hc := hn j (by simpa using And.intro he hj)
    exact hc.add_left (swap_preserves _ hc)
  filter_upwards [h] with n hn
  intro j hj
  by_cases he : key T n i = j
  · subst j
    simpa only [dual_dual,δ_self,bit_pair,cross_zero,oddPart] using
      (symp (dual (key T n i)) (key T n i)).mul_left (swap_diff (key T n i) (A n))
  have hc := hn j (by simpa using And.intro he hj)
  have hu : Commute (gen (dual (key T n i))) (gen j) := by
    simpa only [dual_dual,δ,ite_eq_right he,cross_zero] using symp (dual (key T n i)) j
  exact hu.mul_left (hc.sub_left (swap_preserves _ hc))

end BulkCAR
end Kitaev
