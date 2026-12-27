module

public import Chiral.Echo

/-!
# Stability under bounded linear maps determined on Pauli products
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


abbrev Process := (t : View) → Obs t.side →ₗ[ℂ] Obs t.side
def run (S : Process) (A : Family) : Family := fun t => S t (A t)
def pre (S : Process) (F : Probe x y) : Probe x y := fun s => (F s).comp (S s.t)
def Mild (S : Process) := ∃ c : ℝ, 0 ≤ c ∧ ∀ t : View, 2 ≤ t.side → ∀ X, ‖S t X‖ ≤ c*‖X‖

variable {S T : Process}

theorem Mild.pre (hs : Mild S) (hf : Light F) : Light (pre S F) := by
  obtain ⟨c,hc,hs⟩ := hs
  obtain ⟨d,hd,hf⟩ := hf
  refine ⟨d*c,by positivity,fun s X => (hf s _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs _ s.big _) hd

theorem Mild.run (hs : Mild S) (ha : Small A) : Small (run S A) := by
  obtain ⟨c,hc,hs⟩ := hs
  obtain ⟨d,hd,ha⟩ := ha
  exact ⟨c*d,by positivity,fun t ht => (hs t ht _).trans (mul_le_mul_of_nonneg_left (ha t ht) hc)⟩

theorem Echo.process (h : Echo A B) (hs : Mild S) (ht : Mild T)
    (hh : ∀ l, Seen (run S (word l)) (run T (mirror l))) : Echo (run S A) (run T B) := by
  refine ⟨hs.run h.left,ht.run h.right,?_⟩
  intro x y F G hp
  exact h.seen (F := pre S F) (G := pre T G)
    ⟨hs.pre hp.left,ht.pre hp.right,fun l => hh l hp⟩

def front (A : Family) : Process := fun t => LinearMap.mulLeft ℂ (A t)
def back (A : Family) : Process := fun t => LinearMap.mulRight ℂ (A t)

theorem Small.front (h : Small A) : Mild (front A) := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun t ht X => (norm_mul_le (A t) X).trans
    (mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _))⟩

theorem Small.back (h : Small A) : Mild (back A) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun t ht X => (norm_mul_le X (A t)).trans ?_⟩
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

theorem Echo.mul (h : Echo A B) (k : Echo X Y) : Echo (A*X) (B*Y) := by
  apply k.process h.left.front h.right.front
  intro l
  have he : Echo (run (back (word l)) A) (run (back (mirror l)) B) := by
    apply h.process (echo_word l).left.back (echo_word l).right.back
    intro r
    change Seen (word r*word l) (mirror r*mirror l)
    rw [← word_append,← mirror_append]
    exact (echo_word _).seen
  intro x y F G hp
  exact he.seen hp

theorem Echo.sub (ha : Echo A B) (hb : Echo X Y) : Echo (A-X) (B-Y) := by
  simpa only [star_neg,star_one,neg_smul,one_smul,sub_eq_add_neg] using ha.add (hb.smul (-1))

theorem Echo.comm (ha : Echo A B) (hb : Echo X Y) :
    Echo (fun t => bracket (A t) (X t)) (fun t => bracket (B t) (Y t)) :=
  (ha.mul hb).sub (hb.mul ha)

theorem echo_zero : Echo 0 0 := by
  simpa only [star_zero,zero_smul] using (echo_word []).smul 0

theorem echo_sum {ι : Type} {s : Finset ι} {A B : ι → Family}
    (h : ∀ i ∈ s, Echo (A i) (B i)) : Echo (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using echo_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end PlaneSpin
end Kitaev
