module

public import Chiral.CompactFlow
public import Chiral.LocalImage
public import Chiral.ExactStep
public import Chiral.SpatialBound

/-!
# One continuous quasi-local unitary for the full low-band path
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}
variable {M : unitInterval → Obs L} {A : unitInterval → Obs L} {i j : unitInterval}

theorem Family.between (h : Family M A f b) (hf : ∀ n, 0 ≤ f n) (i j : unitInterval) :
    LocalMap (A j * star (A i)) (decay f) := by
  rcases le_total i j with he|he
  · exact ((h.pair i j he).both hf (by linarith only [i.2.1,j.2.2])).1
  simpa only [star_mul,star_star] using
    ((h.pair j i he).both hf (by linarith only [j.2.1,i.2.2])).2

theorem Family.follows (h : Family (fun i => low3 (M i)) A f b) (hf : ∀ n, 0 ≤ f n)
    (hh : ∀ i, (M i).IsHermitian) (hg : ∀ i, E (M i) 3 < E (M i) 4) :
    Follows M A (decay f) := by
  refine ⟨h.continuous,h.start,fun i => ⟨h.unit i,(h.control i).both hf i.2.2⟩,h.between hf,?_⟩
  intro i D F hD hF
  rw [← low3_eq (hh i) hF (hg i),← low3_eq (hh 0) hD (hg 0)]
  exact h.intertwine i

def uniform (T : SitePath L) (t : unitInterval) := put T (fun _ => (t:ℝ))
def pathCost (a g : ℝ) := decay (growth a (pace a) g)

theorem pathCost_nn (a g : ℝ) (n : ℕ) : 0 ≤ pathCost a g n := decay_nn _ _

theorem along (hL : 2 ≤ L) {T : SitePath L} (hr : Regular T a) (hg : 0 < g)
    (hs : SlowGap T g) :
    ∃ U, Follows (uniform T) U (pathCost a g) := by
  have hp : Route (fun t => put T (fun _ => t)) (fun _ => False) 1 a (pace a) g := by
    apply hr.route hs (w := fun t _ => t) (fun t ht => uniform_slow L ht)
    intro x y hx hxy hy p
    exact ⟨(abs_of_nonneg (sub_nonneg.mpr hxy)).le,Or.inr fun _ _ _ hf => hf.elim⟩
  have hf : Steps (fun i => low3 (uniform T i)) (growth a (pace a) g) (size L a (pace a) g) :=
    fun i j hij => segment hL hp hg i.2.1 hij j.2.2
  obtain ⟨U,hu⟩ := hf.family
  have hv : 0 ≤ pace a := (hp.speed 0 (Set.left_mem_Icc.mpr zero_le_one)).nonneg
  refine ⟨U,hu.follows (growth_nn hr.nonneg hv hg) (fun i => hp.herm i i.2) ?_⟩
  intro i
  exact sub_pos.mp (hg.trans_le (hp.gap _ i.2))

end Continuation
end Kitaev
