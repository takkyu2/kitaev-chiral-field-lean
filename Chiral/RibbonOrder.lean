module

public import Chiral.RibbonBasis
public import Chiral.RibbonPair

/-!
# Ordering by physical signs in the two lattice directions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {S : Fin 3 → Obs L} {G : Fin 3 → Gauge L} {c : Triad (Space L)}

omit [NeZero L] in
theorem wind_label (h : ¬periodic g) : ∃ i : Fin 3, ∀ a, wind g a = hol i a := by
  rcases wind_sign g false with h₁|h₁ <;> rcases wind_sign g true with h₂|h₂
  · exact (h ⟨h₁,h₂⟩).elim
  · exact ⟨2,by intro a; cases a <;> simp [hol,partner,h₁,h₂]⟩
  · exact ⟨1,by intro a; cases a <;> simp [hol,partner,h₁,h₂]⟩
  exact ⟨0,by intro a; cases a <;> simp [hol,partner,h₁,h₂]⟩

theorem order_labels (hl : Even L) (hL : 2 ≤ L) (hg : Function.Injective G)
    (h : ∀ i, Slice (G i) x y m (S i) ∧ S i ≠ 0) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i a, wind (G (e i)) a = hol i a := by
  choose j hj using fun i => wind_label (((h i).1.present (h i).2).2)
  have hin : Function.Injective j := by
    intro i k he
    exact hg (((h i).1.live (h i).2).unique hL hl ((h k).1.live (h k).2)
      (fun a => by rw [hj,hj,he]))
  let e := Equiv.ofBijective j ⟨hin,Finite.surjective_of_injective hin⟩
  refine ⟨e.symm,fun i a => (hj _ _).trans ?_⟩
  change hol (e (e.symm i)) a = _
  rw [Equiv.apply_symm_apply]

/-- Each column is an actual spin vacuum, with the indicated holonomies. -/
structure Resolved (P : Obs L) (x y m : ℝ) (c : Triad (Space L)) : Prop extends Basis3 P c where
  sectors : ∀ i, ∃ g : Gauge L, Slice g x y m (pure (c i)) ∧ ∀ a, wind g a = hol i a

theorem resolve (hl : Even L) (hL : 2 ≤ L) (hg : Function.Injective G)
    (h : ∀ i, Slice (G i) x y m (S i) ∧ S i ≠ 0)
    (ho : ∀ i j, i ≠ j → S i * S j = 0) (hs : ∑ i, S i = P) :
    ∃ c : Triad (Space L), Resolved P x y m c := by
  obtain ⟨e,he⟩ := order_labels hl hL hg h
  choose v hv hw using fun i => ray (h i).1.proj ((h i).1.rank_one hL hl (h i).2)
  refine ⟨fun i => v (e i),⟨fun i => hv _,?_,?_⟩,fun i => ⟨G (e i),?_,he i⟩⟩
  · intro i j hij
    exact inner_zero (hv _) (hv _) (by rw [hw,hw]; exact ho _ _ (e.injective.ne hij))
  · simp only [hw]
    exact (Equiv.sum_comp e S).trans hs
  rw [hw]
  exact (h _).1

end Ribbon
end Kitaev
