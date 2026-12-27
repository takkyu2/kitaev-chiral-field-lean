module

public import Chiral.SeedFirst

/-!
# Freezing the slow weights on a fixed ball, with error scaled by the torus length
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

def slope (s : Cell L → ℝ) (p q : Cell L) := (L:ℝ) * (s q-s p)

omit [NeZero L] in
theorem slope_small (hs : Thermal.Slow s) (hd : rad p q ≤ 9) :
    |slope s p q| ≤ 576 := by
  have hu := hs.2 q p
  rw [rad_symm q p] at hu
  rw [slope,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ))]
  have hh : (rad p q : ℝ) ≤ 9 := by exact_mod_cast hd
  linarith

theorem slope_seed (s : Cell L → ℝ) (p q : Cell L) (α : Kind) :
    (L:ℝ) • (seed s q α - s p • seed 1 q α) = seed (slope s p) q α := by
  cases α <;> simp only [seed,slope,Pi.one_apply,one_smul,smul_add,smul_sub,smul_smul] <;> module

theorem slope_linear (s : Cell L → ℝ) (J : ℝ) (h : Triple) (p q : Cell L) :
    (L:ℝ) • (linearAt s J h q - s p • linearAt 1 J h q) =
      linearAt (slope s p) J h q := by
  simp only [linearAt,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_comm (s p),← smul_sub,smul_comm,slope_seed]

def freezeCap : ℝ := 10000000

structure Frozen (p : Cell L) (X Y : Obs L) : Prop where
  left : Piece (p,false) 9 X freezeCap
  right : Piece (p,false) 9 Y freezeCap
  delta : Piece (p,false) 9 ((L:ℝ) • (X-Y)) freezeCap

theorem unit_slow (L : ℕ) [NeZero L] : Thermal.Slow (1 : Cell L → ℝ) :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩,fun p q => by simp⟩

theorem weak_one (hu : Weak J h u) (hu' : u ≤ 1) : Weak J h 1 :=
  ⟨hu.1.trans hu',fun a => (hu.2 a).trans hu'⟩

theorem freeze_cell (hu : Weak J h 1) (hs : Thermal.Slow s) (hd : rad p q ≤ 8) :
    Piece (p,false) 9 (linearAt s J h q) 21000 ∧
    Piece (p,false) 9 (s p • linearAt 1 J h q) 21000 ∧
    Piece (p,false) 9 ((L:ℝ) • (linearAt s J h q-s p • linearAt 1 J h q)) 21000 := by
  have ht : rad p q + 1 ≤ 9 := by omega
  refine ⟨((linear_piece hu hs q).recenter ht).mono (by norm_num),
    (((linear_piece hu (unit_slow L) q).real (s p)).recenter ht).mono
      (by linarith [slow_abs hs p]),?_⟩
  rw [slope_linear]
  have he (o : Cell L) (ho : rad q o ≤ 1) : |slope s p o| ≤ 576 :=
    slope_small hs ((rad_triangle _ q _).trans (add_le_add hd ho))
  exact ((linear_piece_at hu he).recenter ht).mono (by norm_num)

theorem freeze_root (hu : Weak J h 1) (hs : Thermal.Slow s) (p : Cell L) :
    Frozen p (linearAt s J h p) (s p • linearAt 1 J h p) := by
  obtain ⟨ha,hb,hc⟩ := freeze_cell (p := p) (q := p) hu hs (by simp)
  have he : (21000:ℝ) ≤ freezeCap := by norm_num [freezeCap]
  exact ⟨ha.mono he,hb.mono he,hc.mono he⟩

theorem freeze_nearby (hu : Weak J h 1) (hs : Thermal.Slow s) (p : Cell L) :
    Frozen p (nearby (linearAt s J h) p) (s p • nearby (linearAt 1 J h) p) := by
  have he : ((Propagation.cells p 8).card:ℝ)*21000 ≤ freezeCap := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cells_card p 8))
      (by norm_num : (0:ℝ) ≤ 21000)).trans
    norm_num [freezeCap]
  have ht (q) (hq : q ∈ Propagation.cells p 8) := freeze_cell hu hs (cells_mem.mp hq)
  constructor
  · exact (sum_piece fun q hq => (ht q hq).1).mono he
  · rw [nearby,Finset.smul_sum]
    exact (sum_piece fun q hq => (ht q hq).2.1).mono he
  rw [nearby,nearby,Finset.smul_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
  exact (sum_piece fun q hq => (ht q hq).2.2).mono he

end PlaneSpin
end Kitaev
