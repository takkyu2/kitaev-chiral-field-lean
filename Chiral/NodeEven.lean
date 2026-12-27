module

public import Chiral.NodeDual
public import Chiral.NodeSolve

/-!
# The real exchange counterterms eliminate all opposite-cone responses even in the field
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

def tune (x y : ℝ) (M : Table) : Family :=
  (xPart x y (ab M):ℂ) • exchangeTerm 0 + (yPart x y (ab M):ℂ) • exchangeTerm 1

def tuned (x y : ℝ) (M : Table) : Table :=
  (xPart x y (ab M):ℂ) • bondWave x y 0 + (yPart x y (ab M):ℂ) • bondWave x y 1

theorem actual_tune (x y : ℝ) (M : Table) : Actual (tune x y M) :=
  ((actual_exchange _).smul _).add ((actual_exchange _).smul _)

theorem sound_tune (x y : ℝ) (M : Table) : Sound x y (tune x y M) (tuned x y M) :=
  ((sound_exchange x y 0).smul _).add ((sound_exchange x y 1).smul _)

theorem tuned_diag (x y : ℝ) (M : Table) (l : Bool) : diag (tuned x y M) l = 0 := by
  simp [diag,tuned,bond_diag]

theorem tuned_ab (hx : Near x) (hy : Near y) (M : Table) : ab (tuned x y M) = ab M := by
  change (xPart x y (ab M):ℂ)*ab (bondWave x y 0) + (yPart x y (ab M):ℂ)*ab (bondWave x y 1) = _
  rw [bond_ab,bond_ab,(true_tones hx hy).1,(true_tones hx hy).2.1,solve hx hy]

theorem Sound.tune (ha : Sound x y A M) (hx : Near x) (hy : Near y) (hh : Actual A)
    (hd : ∀ l, diag M l = 0) (hv : Localized (A-PlaneSpin.tune x y M) 6 d) :
    Sound x y (PlaneSpin.blur x y (A-PlaneSpin.tune x y M)) 0 := by
  apply (ha.sub (sound_tune x y M)).clear hx hy (hh.sub (actual_tune _ _ _)) _ _ hv
  · intro l
    change diag M l-diag (tuned x y M) l = 0
    rw [hd,tuned_diag,sub_zero]
  change ab M-ab (tuned x y M) = 0
  rw [tuned_ab hx hy,sub_self]

theorem Sound.even_diag (ha : Sound x y A M) (hx : Near x) (hy : Near y) (hh : Actual A)
    (he : Echo A A) (hv : Localized A 6 d) (l : Bool) : diag M l = 0 :=
  ha.selection hx hy (z := 1) (by rw [one_smul]; exact he) hh (m := 0) hv
    (by rw [color_sq,one_mul]) _ _

theorem Sound.odd_cross (ha : Sound x y A M) (hx : Near x) (hy : Near y) (hh : Actual A)
    (he : Echo A (-A)) (hv : Localized A 6 d) (l : Bool) (e f : Bool) :
    M e l f (!l) = 0 :=
  ha.selection hx hy (z := -1) (by rw [neg_one_smul]; exact he) hh (m := 0) hv
    (by cases l <;> simp [colorSign]) _ _

end PlaneSpin
end Kitaev
