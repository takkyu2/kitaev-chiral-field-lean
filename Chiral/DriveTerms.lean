module

public import Chiral.CellExpr
public import Chiral.DuoFilter

/-!
# Polynomial time differences and transfer of the spin drive
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}
variable {G : Terms d} {g : ℝ}
open Thermal
variable {M : Drive} {t u : ℕ → ℝ} {N : ℕ → ℕ}

theorem Matches.neg (ha : Matches A) : Matches (-A) := by
  simpa only [neg_smul,one_smul] using ha.smul (-1)

theorem Matches.timed {t : ℕ → ℝ} (ha : Matches A) (ht : ∀ n, t n ∈ Set.Icc (0:ℝ) 1) :
    Matches (d := d) (fun n z => (t n:ℂ) • A n z) :=
  ha.times (q := fun n => (t n:ℂ)) (u := 1) (fun n => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ht n).1]; exact (ht n).2)

def live (d : Duo) (M : Drive) (t : ℕ → ℝ) : Terms d := fun n _ p => M.path p (t n)

theorem drive_actions (d : Duo) (M : Drive) (ht : ∀ n, t n ∈ Set.Icc (0:ℝ) 1) :
    Actions (live d M t) M.bill := by
  intro n z p
  have h := M.regular (d.big n z)
  exact ⟨h.herm p _ (ht n),h.atCell p _ (ht n)⟩

theorem drive_cubic (d : Duo) (M : Drive) :
    Compatible (d := d) (fun _ _ p => M.cubic p 0) := by
  intro p
  exact (compatible_center d M.K M.J M.field M.κ p).add
    ((compatible_center d M.base 0 0 M.mass p).add
      ((compatible_center d (fun _ => M.J) M.J M.field 0 p).add
        (compatible_center d M.second 0 0 0 p))).neg

theorem drive_live (d : Duo) (M : Drive) (ht : ∀ n, t n ∈ Set.Icc (0:ℝ) 1) :
    Compatible (live d M t) := by
  intro p
  exact (compatible_center d M.base 0 0 M.mass p).add
    (((compatible_center d (fun _ => M.J) M.J M.field 0 p).add
      (((compatible_center d M.second 0 0 0 p).add ((drive_cubic d M p).timed ht)).timed ht)).timed ht)

def divided (M : Drive) (p : Cell L) (t u : ℝ) :=
  let V := M.linear p 0
  let W := M.pairTerm p 0
  let C := M.cubic p 0
  V + (t:ℂ) • W + (u:ℂ) • W + (t:ℂ) • (t:ℂ) • C +
    (t:ℂ) • (u:ℂ) • C + (u:ℂ) • (u:ℂ) • C

theorem divided_eq (M : Drive) (p : Cell L) (t u : ℝ) :
    M.path p u - M.path p t = (u-t) • divided M p t u := by
  simp only [Drive.path,timed,divided,Drive.cubic,Drive.start,Drive.linear,Drive.finish,
    Drive.pairTerm,Pi.add_apply,Pi.neg_apply,frozen,← Complex.coe_smul,Complex.ofReal_sub]
  module

theorem drive_divided (d : Duo) (M : Drive) (ht : ∀ n, t n ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1) :
    Compatible (d := d) (fun n _ p => divided M p (t n) (u n)) := by
  intro p
  have hl := compatible_center d (fun _ => M.J) M.J M.field 0 p
  have hw := compatible_center d M.second 0 0 0 p
  have hc := drive_cubic d M p
  exact ((((hl.add (hw.timed ht)).add (hw.timed hu)).add ((hc.timed ht).timed ht)).add
    ((hc.timed hu).timed ht)).add ((hc.timed hu).timed hu)

end SpinLimit
end Kitaev
