module

public import Chiral.DriveClock
public import Chiral.OrderedLimit

/-!
# The microscopic drive supplies a uniform mesh of local generators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Frequency Scale Thermal Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {M : Drive} {j k n : ℕ} {g t u c b ε : ℝ}
variable {R H : Obs L} {D F : Frame (Space L)}

def gateTerm (M : Drive) (g : ℝ) (k j : ℕ) (q : Cell L) :=
  let H := atTime M L (before k j)
  generator H (base H) g (M.path q (after k j) - M.path q (before k j))

theorem skew_term (M : Drive) (g : ℝ) (hL : 2 ≤ L) (hk : 0 < k) (j : ℕ) (q : Cell L) :
    star (gateTerm M g k j q) = -gateTerm M g k j q :=
  generator_skew _ _ _ (((M.regular hL).herm q _ (after_bound hk j)).sub
    ((M.regular hL).herm q _ (before_bound k j)))

def meshCost (M : Drive) (g : ℝ) := filterCost (pace M.bill) g 1 1 11 * M.bill

theorem gate_local (M : Drive) (hg : 0 < g) (hL : 2 ≤ L) (hk : 0 < k) (j : ℕ) (q : Cell L) :
    Envelope q 11 (gateTerm M g k j q) (meshCost M g * (k:ℝ)⁻¹) 1 := by
  have hh := atTime_herm M hL (before_bound k j)
  have ht := (change M hL hk j q).generator hh (atTime_speed M hL (before_bound k j))
    (base_spec hh).1 hg 11
  rw [meshCost,mul_assoc]
  exact ⟨ht.1,fun r => by simpa only [gateTerm,one_pow,mul_one] using ht.2 r⟩

theorem gate_scaled (M : Drive) (g : ℝ) (hk : 0 < k) (j : ℕ) (q : Cell L) :
    (k:ℝ) • gateTerm M g k j q =
      generator (atTime M L (before k j)) (base (atTime M L (before k j))) g
        (divided M q (before k j) (after k j)) := by
  have hp : (k:ℝ) ≠ 0 := by positivity
  simp only [gateTerm,divided_eq,stride,Frequency.generator,PlaneSpin.act_scale,
    smul_inv_smul₀ hp]

def meshTerms (d : Duo) (M : Drive) (g : ℝ) (N : ℕ → ℕ) (j : ℕ) : Terms d :=
  fun n _ => gateTerm M g (N n) j

theorem drive_mesh (d : Duo) (M : Drive) (hg : 0 < g) {N : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (ht : Tendsto N atTop atTop) :
    Mesh (meshTerms d M g N) N (meshCost M g) := by
  refine ⟨hn,ht,fun j n z => skew_term M g (d.big n z) (hn n) j,
    fun j n z => gate_local M hg (d.big n z) (hn n) j,?_⟩
  intro f p
  have h₀ (n) := before_bound (N n) (f n)
  have h₁ (n) := after_bound (hn n) (f n)
  have hd (n z) := (base_spec (atTime_herm M (d.big n z) (h₀ n))).1
  have hh := (drive_live d M h₀).filtered (drive_actions d M h₀)
    (drive_divided d M h₀ h₁ p) (D := fun n z =>
      base (atTime M (d.t n z).side (before (N n) (f n)))) hd hg
  convert hh using 1
  funext n z
  exact gate_scaled M g (hn n) (f n) _

def convoy (M : Drive) (g : ℝ) (k L : ℕ) [NeZero L] : Obs L :=
  ordered (whole (gateTerm M g k)) k

theorem convoy_unit (M : Drive) (g : ℝ) (hL : 2 ≤ L) (hk : 0 < k) :
    convoy M g k L ∈ unitary (Obs L) :=
  ordered_unit (whole_skew (skew_term M g hL hk)) _

end SpinLimit
end Kitaev
