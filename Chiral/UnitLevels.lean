module

public import Chiral.FieldScale

/-!
# Rescaling all ordered eigenvalues and all choices of the spectral frame
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}
variable {Q : Input}
variable {C F : ℝ} {s : Cell L → ℝ}
open FinalStep

variable {A B : Obs L}

theorem scale_level (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A = a • B)
    (hp : 0 < a) {n : ℕ} (hn : n+1 ≤ Fintype.card (Space L)) :
    E A (n+1) = a*E B (n+1) := by
  simpa using scalar_level hb ha hn (a := a) (b := 0) (by simpa using he) hp.le

theorem scale_diag (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A = a • B)
    (hp : 0 < a) (hd : Diagonalizes A D) :
    Diagonalizes B D := by
  intro i
  have hh := hd i
  rw [scale_level ha hb he hp i.isLt,he,← Complex.coe_smul,Matrix.smul_mulVec,
    Complex.ofReal_mul,mul_smul] at hh
  exact smul_right_injective (Space L → ℂ) (Complex.ofReal_ne_zero.mpr hp.ne') hh

theorem scale_spacing (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A = a • B)
    (hp : 0 < a) (hL : 2 ≤ L) :
    spacing A = a*spacing B := by
  have h₅ := five_le_dim L hL
  rw [spacing,spacing,mul_sub]
  exact congrArg₂ (· - ·) (scale_level ha hb he hp (n := 3) (by omega))
    (scale_level ha hb he hp (n := 2) (by omega))

namespace Input

def path (Q : Input) (s : Cell L → ℝ) := Q.unit • put Q.model.drive.path s

theorem herm (Q : Input) (hL : 2 ≤ L) : (Q.H L).IsHermitian := spinH_hermitian hL _ _ _ _
theorem herm_target (Q : Input) (hL : 2 ≤ L) :
    (Q.model.drive.target L).IsHermitian := spinH_hermitian hL _ _ _ _
theorem herm_path (Q : Input) (hL : 2 ≤ L) (hs : Slow s) : (Q.path s).IsHermitian := by
  have he := (Q.model.drive.regular hL).hermitian hs
  unfold path IsHermitian
  rw [conjTranspose_smul,star_trivial,he.eq]

end Input

namespace Range
variable (h : Range Q q)
include h

theorem end_eq (L : ℕ) [NeZero L] : Q.path (1 : Cell L → ℝ) = Q.H L := by
  rw [Input.path,Drive.one]
  exact (Input.physical h.pos h.den_pos L).symm

theorem norm_diag (hL : 2 ≤ L) (hD : Diagonalizes (Q.H L) D) :
    Diagonalizes (Q.model.drive.target L) D :=
  scale_diag (Q.herm hL) (Q.herm_target hL) (Input.physical h.pos h.den_pos L) h.physical_pos hD

theorem physical_width (hL : 2 ≤ L) :
    E (Q.H L) 3-E (Q.H L) 1 =
      Q.unit*(E (Q.model.drive.target L) 3 - E (Q.model.drive.target L) 1) := by
  have h₅ := five_le_dim L hL
  have hh {n : ℕ} := scale_level (n := n) (Q.herm hL) (Q.herm_target hL) (Input.physical h.pos h.den_pos L)
    h.physical_pos
  rw [mul_sub]
  exact congrArg₂ (· - ·) (hh (n := 2) (by omega)) (hh (n := 0) (by omega))

theorem physical_gap (hL : 2 ≤ L) (hs : Slow s) :
    spacing (Q.path s) = Q.unit*spacing (put Q.model.drive.path s) :=
  scale_spacing (Q.herm_path hL hs) ((Q.model.drive.regular hL).hermitian hs)
    rfl h.physical_pos hL

end Range

end WeakSpin
end Kitaev
