module

public import Chiral.PlanWindow

/-!
# Iterating up to any prescribed last scale with no intermediate gap hypothesis
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft Paths Majorana FluxBound Matter Bloch
open scoped MatrixOrder

variable {N n l j k : ℕ} {a b c x y κ : ℝ} {P : Plan}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H D : Obs L} {V X Y : Cell L → Obs L}
variable {d : Chart (exactH L x y κ)}

open Filter
namespace Plan
variable (P)

def prior (n : ℕ) := n+2*P.m+26+P.D

theorem transition (hj : j ≤ P.last) (hn : 6 ≤ n) :
    ∀ᶠ N : ℕ in atTop, ∀ x y κ, NearModel x y κ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ A : Obs L,
        Through P N j (P.prior n) x y κ A → Through P N (j+1) n x y κ A := by
  filter_upwards [P.open_window hj (n+10),P.accepts (j := j+1) (by omega),
    large_nat (2*((P.last:ℝ)+2)),allowances_large (P.prior n) P.m] with N hW hS hN hc
  intro x y κ hm
  filter_upwards [hW _ _ _ hm,hS _ _ _ hm] with L hL hrel
  intro inst hl A ha
  obtain ⟨d,V,hv,D,X,Y,h⟩ := ha
  have ht := hL hl
  have hbudget := P.bill ht.size hj hN hc hn (by unfold prior; omega)
  have hd : n+10+P.D ≤ P.prior n := by unfold prior; omega
  exact ⟨d,V,hv.down (by omega),h.step hbudget (P.output_bound ht.size hj).2 (hrel hl)
    (ht.original hv hd d) (fun p => ht.residual hv hd d p (h.tail p) (h.rest p))⟩

theorem iterate (hj : j ≤ P.last) (hn : 6 ≤ n) :
    ∃ l ≥ n, ∀ᶠ N : ℕ in atTop, ∀ x y κ, NearModel x y κ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ A : Obs L,
        Through P N 0 l x y κ A → Through P N j n x y κ A := by
  induction j generalizing n with
  | zero =>
    exact ⟨n,le_rfl,Eventually.of_forall fun _ _ _ _ _ =>
      Eventually.of_forall fun _ _ _ _ h => h⟩
  | succ j ih =>
    have hh : n ≤ P.prior n := by unfold prior; omega
    obtain ⟨l,hl,h⟩ := ih (by omega) (hn.trans hh)
    refine ⟨l,hh.trans hl,?_⟩
    filter_upwards [h,P.transition (j := j) (by omega) hn] with N hi ht
    intro x y κ hm
    filter_upwards [hi _ _ _ hm,ht _ _ _ hm] with L hu hv
    intro inst he A hA
    exact hv he A (hu he A hA)

end Plan

end Schedule
end Kitaev
