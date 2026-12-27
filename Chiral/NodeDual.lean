module

public import Chiral.NodeValues

/-!
# The two opposite-cone entries of a Hermitian response
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

theorem Actual.add (ha : Actual A) (hb : Actual B) : Actual (A+B) := by
  filter_upwards [ha,hb] with t h k using h.add k

theorem Actual.sub (ha : Actual A) (hb : Actual B) : Actual (A-B) := by
  filter_upwards [ha,hb] with t h k using h.sub k

theorem Actual.smul (ha : Actual A) (d : ℝ) : Actual ((d:ℂ) • A) := by
  filter_upwards [ha] with t h
  rw [Pi.smul_apply,Matrix.IsHermitian,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,h.eq]

theorem Actual.reflect (ha : Actual A) : Actual (PlaneSpin.reflect A) := by
  have hs : Tendsto View.rev large large := by
    unfold large
    exact tendsto_comap_iff.mpr tendsto_comap
  exact hs.eventually ha

theorem Actual.join (ha : Actual A) : Actual (PlaneSpin.join A) := ha.add ha.reflect

theorem Actual.moved (ha : Actual A) (o : Tile) : Actual (relocate o A) :=
  (slide_large o).eventually ha

theorem Actual.blur (ha : Actual A) (x y : ℝ) : Actual (PlaneSpin.blur x y A) :=
  ha.add ((((ha.moved _).add (ha.moved _)).sub (ha.add ha)).smul _)

theorem actual_exchange (a : Axis) : Actual (exchangeTerm a) :=
  Eventually.of_forall fun _ => (arm_reflect _ a).herm.neg

theorem actual_three : Actual threeSum := by
  filter_upwards [eventually_large 2] with t h
  simp only [threeSum,Fin.sum_univ_three,Pi.add_apply]
  exact ((triple_reflect h _ _).herm.neg.add (triple_reflect h _ _).herm.neg).add
    (triple_reflect h _ _).herm.neg

theorem Sound.opposite_zero (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hh : Actual A) (hd : ∀ l, diag M l = 0) (hu : ab M = 0) : opposite M = 0 := by
  have hh' (l h) : M false l true h = 0 := by
    cases l <;> cases h
    · exact hd _
    · exact hu
    · rw [ha.ba hx hy hh,hu,star_zero]
    exact hd _
  funext e l f h
  cases e <;> cases f <;> simp [opposite,hh']
  rw [ha.swap hx hy false h true l,hh',neg_zero]

theorem Sound.clear (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hh : Actual A) (hd : ∀ l, diag M l = 0) (hu : ab M = 0) (hv : Localized A 6 d) :
    Sound x y (PlaneSpin.blur x y A) 0 := by
  rw [← ha.opposite_zero hx hy hh hd hu]
  exact ha.blur hx hy hv

end PlaneSpin
end Kitaev
