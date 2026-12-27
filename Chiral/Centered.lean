module

public import Chiral.SpinInverse
public import Chiral.VacuumGrid

/-!
# Centering both sublattices at the endpoints of an arbitrary colored bond
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

def origin (i : Site L) (p : Cell L) : Site L :=
  (if i.2 then i.1-p else i.1+p, i.2)

def site (i : Site L) (a : Axis) (b : Bool) (p : Cell L) : Site L :=
  if b then nbr (origin i p) a else origin i p

def shift (L : ℕ) (a j : Axis) := offset L j - offset L a

def move (L : ℕ) (a j : Axis) (b : Bool) := if b then -shift L a j else shift L a j

def spinSign (i : Site L) (b : Bool) : ℂ := if b then signAt i else 1

def localLeg (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (b : Bool) (p : Cell L) := spinSign i b • arrow U f (site i a b p)

omit [NeZero L] in
theorem site_injective (i : Site L) (a : Axis) (b c : Bool) (p q : Cell L) :
    site i a b p = site i a c q ↔ b = c ∧ p = q := by
  cases i with | mk r u =>
    cases u <;> cases b <;> cases c <;> simp [site,origin,nbr]

omit [NeZero L] in
theorem site_neighbor (i : Site L) (a j : Axis) (b : Bool) (p : Cell L) :
    nbr (site i a b p) j = site i a (!b) (p + move L a j b) := by
  cases i with | mk r u =>
    cases u <;> cases b <;> simp [site,origin,nbr,move,shift] <;> abel

omit [NeZero L] in
theorem spinSign_star (i : Site L) (b : Bool) : star (spinSign i b) = spinSign i b := by
  cases i with | mk r u => cases u <;> cases b <;> simp [spinSign,signAt]

omit [NeZero L] in
theorem spinSign_sq (i : Site L) (b : Bool) : spinSign i b * spinSign i b = 1 := by
  cases b <;> simp [spinSign,sign_sq]

omit [DecidableEq d] in
theorem at_origin (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis) :
    localLeg U f i a false 0 = arrow U f i ∧
    localLeg U f i a true 0 = signAt i • arrow U f (nbr i a) := by
  simp [localLeg,spinSign,site,origin]

theorem leg_car (hu : Legs U) (hf : Silent i f) (a : Axis) (b c : Bool) (p q : Cell L) :
    let A := localLeg U f i a
    star (A b p) * A c q + star (A c q) * A b p = if b = c ∧ p = q then 2 else 0 := by
  dsimp only [localLeg,arrow]
  simp only [star_smul,spinSign_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    attach_product (wave_unit hu hf.2.1)]
  rw [mul_comm (spinSign i c),← smul_add,hu.car]
  simp only [site_injective]
  split
  next h => rw [h.1,spinSign_sq,one_smul]
  rw [smul_zero]

theorem leg_skew (hu : Legs U) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (b : Bool) (p : Cell L) :
    ∃ z : ℂ, localLeg U f i a b p - star (localLeg U f i a b p) = z • (1:Op d) := by
  refine ⟨spinSign i b*(Complex.I*(2*(f (site i a b p):ℂ))),?_⟩
  rw [localLeg,star_smul,spinSign_star,← smul_sub,arrow,attach,star_smul,star_mul,
    star_star,Complex.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add,← smul_add,wave_car hu,
    smul_smul,smul_smul,mul_assoc]

end Bath

end Defect
end Kitaev
