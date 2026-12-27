module

public import Chiral.RibbonMeans

/-!
# Support of a commutator with the microscopic Hamiltonian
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

open Frequency

theorem Supported.apply (h : Supported a p r X) (i : Site L) (hi : r < width a p i.1)
    (b : Axis) : Commute X (σ i b) :=
  h i (by simpa using hi) b

theorem Supported.enlarge (h : Supported a p r X) (hrs : r ≤ s) : Supported a p s X :=
  fun i hi => h.apply i (lt_of_le_of_lt hrs (by simpa using hi))

theorem Supported.star (h : Supported a p r X) : Supported a p r (star X) := ext_star h
theorem Supported.mul (h : Supported a p r X) (g : Supported a p r Y) :
    Supported a p r (X*Y) := ext_mul h g
theorem Supported.sub (h : Supported a p r X) (g : Supported a p r Y) :
    Supported a p r (X-Y) := (exterior _).sub_mem h g

theorem Supported.opposite (h : Supported a p r X) (hL : 2 ≤ L) (hr : r+s < L/2) :
    X ∈ exterior (strip a (far p) s) := by
  intro i hi
  apply h.apply
  have hh := width_tri a p i.1 (far p)
  rw [width_far hL,width_symm _ _ (far p)] at hh
  rw [in_strip] at hi
  omega

theorem Supported.local_comm (h : Supported a p r X) {i : Site L} (hy : Local i s Y)
    (hi : r+s < width a p i.1) : Commute X Y := by
  apply Pauli.disjoint ((strip a p r) ×ˢ Finset.univ)
  · intro j hj
    exact h.apply _ (by simpa using hj) _
  rintro ⟨j,b⟩ hj
  have hh : width a p j.1 ≤ r := by simpa using hj
  have ht := width_tri a p j.1 i.1
  rw [width_symm a j.1 i.1] at ht
  have hv := width_le a i.1 j.1
  exact hy j (show s < rad i.1 j.1 by omega) _

theorem Supported.piece (h : Supported a p r X) {i : Site L} (hy : Local i s Y) :
    Supported a p (r+2*s) (bracket Y X) := by
  by_cases hi : r+s < width a p i.1
  · rw [bracket,(h.local_comm hy hi).eq,sub_self]
    exact (exterior _).zero_mem
  have hs : Supported a p (r+2*s) Y := by
    intro j hj
    have ht := width_tri a p i.1 j.1
    have hv := width_le a i.1 j.1
    have hu : r+2*s < width a p j.1 := by simpa using hj
    exact hy _ (show s < rad i.1 j.1 by omega)
  have he := h.enlarge (Nat.le_add_right _ (2*s))
  exact (hs.mul he).sub (he.mul hs)

theorem Supported.layer (h : Supported a p r X) (hl : Propagation.Layer A s ε) :
    Supported a p (r+2*s) (bracket A X) := by
  obtain ⟨Z,rfl,hZ⟩ := hl
  rw [bracket,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (exterior _).sum_mem fun u _ => h.piece (hZ u).loc

end Ribbon
end Kitaev
