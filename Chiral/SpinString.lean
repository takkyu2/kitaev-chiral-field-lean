module

public import Chiral.SpinPair
public import Chiral.OffDiag

/-!
# Explicit spin strings in one fixed gauge on all three sheets
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}

def signAt (g : Gauge L) (p : Cell L) :=
  (∏ t ∈ Finset.range p.1.val, sg (g (lineCell L false t,false))) *
    ∏ t ∈ Finset.range p.2.val, sg (g ((p.1,0)+lineCell L true t,true))

omit [NeZero L] in
theorem sign_sq (g : Gauge L) (p : Cell L) : signAt g p * signAt g p = 1 := by
  rw [signAt,mul_mul_mul_comm,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  simp [sg_mul,show sg false = 1 by rfl]

omit [NeZero L] in
theorem sign_real (g : Gauge L) (p : Cell L) : star (signAt g p) = signAt g p := by
  simp [signAt,star_prod,sg_star]

theorem wire_sector (g : Gauge L) (p : Cell L) :
    wire p * sector g = signAt g p • (segment 0 p * sector g) := by
  have hx : (0 : Cell L) + lineCell L false p.1.val = (p.1,0) := by simp [lineCell]
  have hy : (p.1,0) + lineCell L true p.2.val = p := by ext <;> simp [lineCell]
  have hc := (path_sector (segment_path (p.1,0) p) g).eq
  rw [wire,mul_assoc,around_segment,hy,Matrix.mul_smul,hc,← mul_assoc,around_segment,hx,
    Matrix.smul_mul,mul_assoc _ (sector g),← hc,← mul_assoc,segment_mul,smul_smul,mul_comm]
  simp [signAt]

theorem string_sector (g : Gauge L) (i : Pin L) :
    stringLeg i * sector g = signAt g (Patch.cell i) •
      (star (stem 0) * leg i * sector g) := by
  cases i with
  | inl p => exact wire_sector g p
  | inr p =>
    change Complex.I • (wire p * az p) * sector g =
      signAt g p • (star (stem 0) * (Complex.I • (stem p * az p)) * sector g)
    rw [Matrix.smul_mul,mul_assoc,(az_sector p g).eq,← mul_assoc,wire_sector,
      Matrix.smul_mul,mul_assoc _ (sector g),← (az_sector p g).eq,← mul_assoc,smul_comm,
      Matrix.mul_smul,Matrix.smul_mul,← mul_assoc]
    rfl

end Effective
end Kitaev
