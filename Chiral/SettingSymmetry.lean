module

public import Chiral.SettingPath

/-!
# Hermitian cells, and exact commutation of the correction with the flux projection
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

open Thermal
variable {M : Setting}

def StableCell (X : Obs L) := X.IsHermitian ∧ Commute X (flat L)

theorem StableCell.add (hx : StableCell X) (hy : StableCell Y) : StableCell (X+Y) :=
  ⟨hx.1.add hy.1,hx.2.add_left hy.2⟩
theorem StableCell.sub (hx : StableCell X) (hy : StableCell Y) : StableCell (X-Y) :=
  ⟨hx.1.sub hy.1,hx.2.sub_left hy.2⟩
theorem StableCell.real (hx : StableCell X) (v : ℝ) : StableCell (v • X) :=
  ⟨herm_real hx.1 _,hx.2.smul_left _⟩

theorem stable_link (p : Cell L) (a : Axis) : StableCell (link a p) := by
  simp only [link,layout,exchangeTerm,sourceSite,View.origin]
  exact ⟨(arm_reflect _ _).herm.neg,vacuum_commute fun _ _ => (arm_W _ _ _).neg_left⟩

theorem stable_chiral (hL : 2 ≤ L) (p : Cell L) : StableCell (chiralCell p) := by
  rw [chiral_eq]
  refine ⟨(herm_sum fun b => herm_sum fun a => (triple_reflect hL (p,b) a).herm).neg,?_⟩
  exact vacuum_commute fun _ _ => (Commute.sum_left _ _ _ fun _ _ =>
    Commute.sum_left _ _ _ fun _ _ => triple_W _ _ _).neg_left

namespace Setting
variable (M)

theorem stable_quad (p : Cell L) : StableCell (M.quad p) := by
  rw [M.quad_eq]
  exact ((stable_link _ _).real _).add ((stable_link _ _).real _)

theorem stable_cube (hL : 2 ≤ L) (p : Cell L) : StableCell (M.cube p) := by
  rw [M.cube_eq]
  exact (((stable_link _ _).real _).add ((stable_link _ _).real _)).add
    ((stable_chiral hL _).real _)

theorem stable_deduct (hL : 2 ≤ L) (s : Cell L → ℝ) (p : Cell L) :
    StableCell (deduction M.x M.y M.J M.h s p) :=
  ((M.stable_quad p).real (s p^2)).add ((M.stable_cube hL p).real (s p^3))

theorem stable_extra (hL : 2 ≤ L) (s : Cell L → ℝ) (p : Cell L) : StableCell (M.extra s p) :=
  (((M.stable_quad p).add (M.stable_cube hL p)).add
    ((stable_chiral hL p).real M.κ)).sub (M.stable_deduct hL s p)

end Setting

theorem slice_herm (i : Site L) (a : Axis) : (starSlice x y w i a).IsHermitian := by
  refine IsHermitian.neg (herm_sum fun b => herm_sum fun c => ?_)
  split
  · exact tricom_herm (herm_ends _ _) (herm_ends _ _) (herm_ends _ _) _ _ _
  exact isHermitian_zero

theorem balance_herm (x y : ℝ) (s : Cell L → ℝ) (p : Cell L) :
    (balance x y s p).IsHermitian :=
  (herm_sum fun a => herm_real (slice_herm _ a) _).sub
    (herm_sum fun a => herm_real (slice_herm _ a) _)

theorem adjusted_herm (M : Setting) (hL : 2 ≤ L) (s : Cell L → ℝ) (p : Cell L) :
    (adjusted M.x M.y M.J M.h s p).IsHermitian := by
  have hf := first_herm s M.J M.h
  have hg := linear_herm s M.J M.h p
  exact ((bicom_herm hg hf _ _ _).add ((tricom_herm hg hf hf _ _ _).sub
    (herm_real (balance_herm _ _ _ _) _))).sub (M.stable_deduct hL s p).1

end PlaneSpin
end Kitaev
