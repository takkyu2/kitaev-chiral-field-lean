module

public import Chiral.DuoPicard
public import Chiral.SmallExponential

/-!
# Time ordered products for growing numbers of small uniform increments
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
variable {N : ℕ → ℕ} {U V : ℕ → Items d}

open NormedSpace

def ordered (H : ℕ → Obs L) : ℕ → Obs L
  | 0 => 1
  | j+1 => exp (H j) * ordered H j

theorem ordered_unit {H : ℕ → Obs L} (hs : ∀ j, star (H j) = -H j) (k : ℕ) :
    ordered H k ∈ unitary (Obs L) := by
  induction k with
  | zero => exact OneMemClass.one_mem _
  | succ j ih =>
    rw [ordered]
    exact (unitary _).mul_mem (by simpa only [one_smul] using exp_unit (hs j) 1) ih

def product (U : ℕ → Items d) (j : ℕ) : Items d :=
  fun n z => ordered (fun i => U i n z) j

theorem ordered_recur (hn : ∀ n, 0 < N n)
    (hs : ∀ j n z, star (U j n z) = -U j n z) :
    Recurs N (fun i => boost N (jump (U i))) (product U) := by
  refine ⟨rfl,fun n z j _ => (CStarRing.norm_of_mem_unitary
    (ordered_unit (fun i => hs i n z) j)).le,?_⟩
  intro n z j _
  have hp : (0:ℝ) < N n := by exact_mod_cast hn n
  simp only [product,ordered,boost,SpinLimit.jump,Matrix.smul_mul,inv_smul_smul₀ hp.ne',
    sub_mul,one_mul,add_sub_cancel]

theorem product_match (hn : ∀ n, 0 < N n) (ht : Tendsto N atTop atTop)
    (hu : Uniform (fun j => boost N (U j)))
    (hs : ∀ j n z, star (U j n z) = -U j n z)
    (hb : ∀ j n z, ‖boost N (U j) n z‖ ≤ b) :
    Matches (picked (product U) N) := by
  refine (ordered_recur hn hs).final ?_ (fun i => jump_le (hs i) (hb i)) hn
  intro f
  exact jump_match (A := picked U f) (hu f) (fun n z => hs (f n) n z) ht

end SpinLimit
end Kitaev
