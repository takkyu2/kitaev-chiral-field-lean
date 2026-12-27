module

public import Chiral.FarProduct
public import Chiral.FarCompare

/-!
# The remote spin test for filtered endpoint pairs
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

namespace Orbit
variable {U V W S : Sheet}

open Coupled

def pair (a : Axis) : Sheet := fun o => Coupled.ends (home o.L) a

theorem pair_size (a : Axis) : UniformSheet (pair a) :=
  ⟨2,by norm_num,fun o => (ends_piece _ _).size⟩

theorem protected_pair (a : Axis) : Protected (pair a) :=
  ⟨pair_size a,_,pair_size a,⟨0,Eventually.of_forall fun _ => by simp⟩,fun o => o.guard.spin a⟩

theorem Protected.zero : Protected (fun _ => 0) := by
  simpa only [zero_smul] using (protected_pair 0).smul 0

theorem Protected.sum {ι : Type} (s : Finset ι) {F : ι → Sheet} (h : ∀ i, Protected (F i)) :
    Protected (fun o => ∑ i ∈ s, F i o) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Protected.zero
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

def cutFrame (o : Orbit) := (eigenbasis_exists (severed_herm (away o.L))).choose

theorem cutFrame_ok (o : Orbit) : Diagonalizes (severed (away o.L)) o.cutFrame :=
  (eigenbasis_exists (severed_herm (away o.L))).choose_spec

theorem distant_small (o : Orbit) :
    0 ≤ distantPrice isoV 6/(o.L:ℝ)^6 :=
  div_nonneg (distant_nn isoV_nn _) (by positivity)

theorem fades_of_motion (h : ∀ o : Orbit,
    ‖U o-V o‖ ≤ d * (distantPrice isoV 6/(o.L:ℝ)^6)) : Fades V U := by
  refine ⟨d*distantPrice isoV 6,Eventually.of_forall fun o => ?_⟩
  rw [norm_sub_rev]
  have he := h o
  rw [← mul_div_assoc] at he
  have hp : 0 < (o.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact (le_div_iff₀ (by positivity)).mp he

theorem protected_slow (hw : 0 < w) (a : Axis) :
    Protected (fun o => slow 1 1 w (pair a o)) := by
  let C : Sheet := fun o => channel (severed (away o.L)) o.cutFrame w (pair a o)
  have hn := moment_nn 0
  refine ⟨⟨moment 0 * 2,by positivity,fun o =>
    (channel_le (static_all _ _ _) (chosen_diag _ _ _) hw _).trans
      (mul_le_mul_of_nonneg_left (ends_piece _ _).size hn)⟩,C,
    ⟨moment 0 * 2,by positivity,fun o =>
    (channel_le (severed_herm _) o.cutFrame_ok hw _).trans
      (mul_le_mul_of_nonneg_left (ends_piece _ _).size hn)⟩,?_,
      fun o => o.guard.filtered o.cutFrame_ok a _⟩
  exact fades_of_motion (d := driftPrice w 6 1) fun o => (o.motion a).channel
    o.distant_small (static_all _ _ _) (chosen_diag _ _ _) (severed_herm _) o.cutFrame_ok hw

theorem protected_tilt (hw : 0 < w) (a : Axis) :
    Protected (fun o => tilt 1 1 w (pair a o)) := by
  let C : Sheet := fun o => Frequency.generator (severed (away o.L)) o.cutFrame w (pair a o)
  have hn := moment_nn 1
  refine ⟨⟨2*Real.pi*moment 1 * 2 / w,by positivity,fun o =>
    (generator_le (static_all _ _ _) (chosen_diag _ _ _) hw _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ends_piece _ _).size
        (by positivity)) hw.le)⟩,C,
    ⟨2*Real.pi*moment 1 * 2 / w,by positivity,fun o =>
    (generator_le (severed_herm _) o.cutFrame_ok hw _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ends_piece _ _).size
        (by positivity)) hw.le)⟩,?_,fun o => o.guard.filtered o.cutFrame_ok a _⟩
  exact fades_of_motion (d := driftPrice w 6 2) fun o => (o.motion a).generator
    o.distant_small (static_all _ _ _) (chosen_diag _ _ _) (severed_herm _) o.cutFrame_ok hw

end Orbit

end PlaneSpin
end Kitaev
