module

public import Chiral.CubicPeriodic

/-!
# An unbounded family of all periodic reference vacua and stars
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

/-- All choices are allowed to vary, including the center and the gauge. -/
structure Point where
  side : ℕ
  [nz : NeZero side]
  large : 10^430 ≤ side
  even : Even side
  g : Gauge side
  flat : nflux g = 0
  period : periodic g
  Q : Obs side
  vac : VacuumBlock g 1 1 Q
  i : Site side
  f : Site side → ℝ
  silent : Silent i f

attribute [instance] Point.nz

def world : Filter Point := comap Point.side atTop

set_option exponentiation.threshold 512 in
theorem unbounded (n : ℕ) : ∃ p : Point, n ≤ p.side := by
  let L := 6 * (n + 10^430)
  have he : 6 ∣ L := dvd_mul_right _ _
  have hl : Even L := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans he)
  have hb : 10^430 ≤ L := by dsimp [L]; omega
  have : NeZero L := ⟨ne_of_gt ((by decide +kernel : 0 < (10:ℕ)^430).trans_le hb)⟩
  obtain ⟨g,Q,hg,hp,hv,hj⟩ := finite_cubic hb he
  let i : Site L := (0,false)
  obtain ⟨f,_,_,hf,_⟩ := hj i
  exact ⟨⟨L,hb,hl,g,hg,hp,Q,hv,i,f,hf⟩,show n ≤ L by dsimp [L]; omega⟩

instance : world.NeBot := by
  rw [world,comap_neBot_iff_frequently,frequently_atTop]
  intro n
  obtain ⟨p,hp⟩ := unbounded n
  exact ⟨p.side,hp,p,rfl⟩

theorem at_size (n : ℕ) : ∀ᶠ p in world, n ≤ p.side :=
  tendsto_comap.eventually (eventually_ge_atTop n)

theorem small (u : ℝ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ p in world, u / (p.side:ℝ) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (u/ε)
  filter_upwards [at_size n] with p hp
  rw [div_lt_iff₀ (Lpos _),mul_comm]
  exact (div_lt_iff₀ he).mp (hn.trans_le (Nat.cast_le.mpr hp))

abbrev Spin (p : Point) := Obs p.side
abbrev Field := (p : Point) → Spin p
def R (p : Point) := averageState p.Q
def T (p : Point) := Wick.kinetic p.g
def A (p : Point) := pivot p.g p.f p.i
def E (a : Axis) (p : Point) := linkAt (rails p.g) p.i a
def P (p : Point) := sector p.g
def G (a : Axis) (p : Point) := fixedRay p.g p.i a
def C (p : Point) := create (rails p.g) p.f p.i 2

theorem Point.huge (p : Point) : 2^246 ≤ p.side :=
  (by decide +kernel : 2^246 ≤ (10:ℕ)^430).trans p.large

theorem Point.hs (p : Point) : 2 ≤ p.side :=
  (by decide +kernel : 2 ≤ (10:ℕ)^430).trans p.large

theorem state (p : Point) : State (R p) := average_state p.vac.1 p.vac.2.1

theorem system (p : Point) : StarSystem (P p) (T p) (A p) (fun a => E a p) (fun a => G a p) :=
  physical_system p.huge p.even p.flat p.period p.silent

theorem cliff (p : Point) : EdgeClifford (fun a => E a p) :=
  link_clifford (rail_legs p.period) p.hs p.i

theorem vacuum (p : Point) : P p * R p = R p ∧ T p * R p = 0 := by
  have h := (vacuum_iff p.hs p.even p.flat p.period p.vac).mp p.vac.1.isIdempotentElem.eq
  rw [P,T,R,averageState,Matrix.mul_smul,Matrix.mul_smul,h.1,h.2,smul_zero]
  exact ⟨rfl,rfl⟩

theorem modes (p : Point) : Modes (T p) (R p) (P p) (C p) :=
  (physical_channels p.hs p.even p.flat p.period p.vac p.silent 2).1

end Plane

end Defect
end Kitaev
