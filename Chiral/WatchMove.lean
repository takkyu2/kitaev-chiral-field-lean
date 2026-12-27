module

public import Chiral.WatchCost
public import Chiral.WatchFlow
public import Chiral.WatchTail

/-!
# Growth under arbitrary time-dependent Hamiltonians, including backwards motion
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {U G : ℝ → Obs L}

theorem Watches.move (h : Watches p B s n X a) (hB : 0 < B) (hu : Motion U G)
    (hg : ∀ u, |u| ≤ |t| → Small B (n+6) (G u) b) :
    Watches p B s n (dress (star (U t)) X) (a * Real.exp (rowPrice n * B^2 * b * |t|)) := by
  let V (u : ℝ) := dress (star (U u)) X
  let w := weightAt p B s n
  let f (u : ℝ) (q : Cell L) := w q • dress (U u) (probe q B (V u))
  let d (u : ℝ) (q : Cell L) := w q • dress (U u) (visible q B (G u) (V u))
  have hw (q) : 0 ≤ w q := weightAt_nn _ _ _ _ _
  have eq (u q) : ‖f u q‖ = w q * ‖probe q B (V u)‖ := by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (hw _),norm_dress (hu.unit u)]
  have hd (u) : HasDerivAt f (d u) u :=
    hasDerivAt_pi.mpr fun q => (hu.probe_deriv q B X u).const_smul (w q)
  have h0 : ‖f 0‖ ≤ a := by
    apply (pi_norm_le_iff_of_nonneg h.nn).mpr
    intro q
    rw [eq,show V 0 = X by simp [V,dress,hu.initial]]
    exact h q
  have hb (u) (ht : |u| ≤ |t|) : ‖d u‖ ≤ rowPrice n * B^2 * b * ‖f u‖ := by
    have hv : Watches p B s n (V u) ‖f u‖ :=
      fun q => (eq u q).symm.trans_le (norm_le_pi_norm _ _)
    have := rowPrice_nn n
    have := (hg u ht).nn
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro q
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (hw _),norm_dress (hu.unit _)]
    exact hv.cost hB q (hg u ht)
  intro q
  exact ((eq t q).symm.trans_le (norm_le_pi_norm _ _)).trans (grow_to hd h0 hb)

theorem Motion.fixed (h : star Y = -Y) :
    Motion (fun t => NormedSpace.exp (t • Y)) (fun _ => Y) :=
  ⟨by simp, exp_unit h, fun _ => h, fun t => hasDerivAt_exp_smul_const Y t⟩

theorem Watches.fixed (h : Watches p B s n X a) (hB : 0 < B) (hy : star Y = -Y)
    (hg : Small B (n+6) Y b) (t : ℝ) :
    Watches p B s n (flow Y t X) (a * Real.exp (rowPrice n * B^2 * b * |t|)) := by
  rw [flow_dress hy]
  have he := Watches.move (U := fun r : ℝ => NormedSpace.exp (r • Y)) (G := fun _ => Y) h (t := t) (b := b) hB (Motion.fixed hy) (fun _ _ => hg)
  exact he

end Scale
end Kitaev
