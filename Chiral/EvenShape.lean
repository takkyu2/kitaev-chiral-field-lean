module

public import Chiral.SeedSelection
public import Chiral.NodeCancel
public import Chiral.StarMass

/-!
# The second and third order time-even local interactions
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

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

variable {α β γ : Kind} {o : Cell L}

def sprout (α : Kind) : Family := fun t => unitSeed (t.center,t.flip) α
def spread (α : Kind) : Family := fun t => ∑ r ∈ box 8, unitSeed (t.site (r,false)) α

def pairJet (x y : ℝ) (α : Kind) : Family :=
  fun t => bicom x y cutEnergy (sprout α t) (spread α t)

def tripleJet (x y : ℝ) (α β γ : Kind) : Family :=
  fun t => tricom x y cutEnergy (sprout α t) (spread β t) (spread γ t)

def mixedJet (x y : ℝ) (a : Axis) : Family :=
  tripleJet x y none a a + tripleJet x y a none a + tripleJet x y a a none

def evenTwo (x y J : ℝ) (h : Triple) : Family :=
  fun t => ∑ α : Kind, (coeff J h α)^2 • pairJet x y α t

def evenThree (x y J : ℝ) (h : Triple) : Family :=
  fun t => ∑ a : Axis, (J*(h a)^2) • mixedJet x y a t

theorem view_bunch (hL : 16 < L) (p : Cell L) (α : Kind) :
    layout (spread α) L p = bunch p α := by
  change (∑ r ∈ box 8, unitSeed (p+delta L r,false) α) =
    ∑ q ∈ Propagation.cells p 8, unitSeed (q,false) α
  refine Finset.sum_bij (fun r _ => p+delta L r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    have hd := (mem_box r).mp hr
    rw [cells_mem,rad_delta (r := 8) hL _ hd]
    exact hd
  · intro r hr t ht he
    have hu := congrArg (fun q => unwrap p q 8) he
    rwa [unwrap_delta (r := 8) hL _ ((mem_box _).mp hr),
      unwrap_delta (r := 8) hL _ ((mem_box _).mp ht)] at hu
  intro q hq
  exact ⟨unwrap p q 8,(mem_box _).mpr (unwrap_size (cells_mem.mp hq)),unwrap_back _ _ _⟩

theorem nearby_one (J : ℝ) (h : Triple) (p : Cell L) :
    nearby (linearAt 1 J h) p = ∑ α : Kind, coeff J h α • bunch p α := by
  simp only [nearby,linearAt,seed_one,bunch,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem two_shape (hl : Even L) (hL : 16 < L) (p : Cell L) :
    flat L * bicom x y cutEnergy (linearAt 1 J h p) (nearby (linearAt 1 J h) p) * flat L =
      flat L * layout (evenTwo x y J h) L p * flat L := by
  rw [nearby_one]
  have he (α : Kind) : spread α ⟨L,p,false⟩ = bunch p α := view_bunch hL p α
  simp only [linearAt,seed_one,bicom_sum1,bicom_sum2,bicom_real1,bicom_real2,
    layout,evenTwo,pairJet,sprout,he,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α,smul_smul,pow_two]
  · intro β _ hb
    rw [pick_two hl hb,smul_zero]
  simp

end PlaneSpin
end Kitaev
