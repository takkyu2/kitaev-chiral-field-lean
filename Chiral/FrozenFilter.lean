module

public import Chiral.FrozenSeed
public import Chiral.EvenBounds

/-!
# Volume-independent error constants for the frozen filters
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

def freeze₂ := 2*biBill cutEnergy 9 0 freezeCap
def freeze₃ := 3*triBill cutEnergy 9 0 freezeCap

theorem Frozen.bi (hx : Near x) (hy : Near y) (ha : Frozen p X Q) (hb : Frozen p Y P) :
    (L:ℝ) * ‖bicom x y cutEnergy X Y - bicom x y cutEnergy Q P‖ ≤ freeze₂ := by
  have hh : bicom x y cutEnergy (X-Q) Y + bicom x y cutEnergy Q (Y-P) =
      bicom x y cutEnergy X Y - bicom x y cutEnergy Q P := by
    have hu := bicom_add1 (X := X-Q) (V := Q) (Y := Y) (x := x) (y := y) (w := cutEnergy)
    have hv := bicom_add2 (X := Q) (Y := Y-P) (V := P) (x := x) (y := y) (w := cutEnergy)
    rw [sub_add_cancel] at hu hv
    rw [eq_sub_iff_add_eq,add_assoc,← hv,← hu]
  have ht := (bicom_env hx hy cutEnergy_pos ha.delta hb.left 0).add
    (bicom_env hx hy cutEnergy_pos ha.right hb.delta 0)
  have he := ht.norm
  rw [bicom_real1,bicom_real2,← smul_add,hh,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (L:ℝ))] at he
  exact he.trans_eq (by rw [freeze₂,two_mul])

theorem Frozen.tri (hx : Near x) (hy : Near y) (ha : Frozen p X Q) (hb : Frozen p Y P)
    (hc : Frozen p Z T) :
    (L:ℝ) * ‖tricom x y cutEnergy X Y Z - tricom x y cutEnergy Q P T‖ ≤ freeze₃ := by
  let G := tricom (L := L) x y cutEnergy
  have hg : Additive3 G := tricom_add _ _ _
  have hh : G (X-Q) Y Z + G Q (Y-P) Z + G Q P (Z-T) = G X Y Z - G Q P T := by
    rw [eq_sub_iff_add_eq,add_assoc,← hg.three,sub_add_cancel,
      add_assoc,← hg.two,sub_add_cancel,← hg.one,sub_add_cancel]
  have ht := ((tricom_env hx hy cutEnergy_pos ha.delta hb.left hc.left 0).add
    (tricom_env hx hy cutEnergy_pos ha.right hb.delta hc.left 0)).add
    (tricom_env hx hy cutEnergy_pos ha.right hb.right hc.delta 0)
  have he := ht.norm
  unfold G at hh
  rw [tricom_real1,tricom_real2,tricom_real3,← smul_add,← smul_add,hh,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ))] at he
  exact he.trans_eq (by unfold freeze₃; ring)

end PlaneSpin
end Kitaev
