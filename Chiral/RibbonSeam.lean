module

public import Chiral.RibbonPath

/-!
# A single holonomy change is invisible away from its transverse strip
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

theorem ext_pin (h : X ∈ exterior (strip a p r)) (g : Gauge L)
    (i : Pin L) (hi : width a p (Patch.cell i) ≤ r) :
    Commute (star (leg (.inl p)) * leg i) (sector g * X * sector g) := by
  cases i with
  | inl q => exact ext_path h g hi
  | inr q =>
    change Commute (star (stem p) * (Complex.I • (stem q * az q))) _
    rw [Matrix.mul_smul,← mul_assoc]
    have hc := az_sector q g
    exact ((ext_path h g hi).mul_left
      ((hc.mul_right (ext_z h hi)).mul_right hc)).smul_left _

theorem ext_cut (hl : Even L) (h : X ∈ exterior (strip a p r)) :
    Commute X (Paths.cut hl p a) := by
  have hh (b : Bool) (j : Site L) (e : Axis) :
      Commute X (if cutBits hl p a b j = 1 then σ j e else 1) := by
    by_cases ht : width a p j.1 ≤ r
    · split
      · exact h j ((in_strip _).mpr ht) e
      exact Commute.one_right _
    have hm := line_off (lt_of_le_of_lt (Nat.zero_le r) (lt_of_not_ge ht))
    simp [cutBits,dualBits,hm]
  exact (word_commute fun j _ => hh false j 1).mul_right (word_commute fun j _ => hh true j 0)

theorem ext_seam (hl : Even L) (h : X ∈ exterior (strip a p r)) (hf : f (!a) = 0) :
    Commute X (seam hl p f) := by
  have hh (b : Bool) : Commute X (halfTwist hl p b f) := by
    by_cases hb : b = a
    · subst b
      rw [halfTwist]
      split
      · exact ext_cut hl h
      exact Commute.one_right _
    have hv : b = !a := by cases a <;> cases b <;> simp_all
    simp [halfTwist,hv,hf]
  exact (hh false).mul_right (hh true)

omit [NeZero L] in
theorem shift_eq (hf : f (!a) = 0) (hp : coord a q = coord a p) (b : Bool) (k : Gauge L) :
    twistedShift q f k b = twistedShift p f k b := by
  have he (u : Cell L) : f b * dualLine (u-q) b = f b * dualLine (u-p) b := by
    cases a <;> cases b <;> simp [coord,dualLine] at hp hf ⊢ <;> simp [hf,hp]
  simp only [twistedShift,he]

theorem agree_far (hf : f (!a) = 0) (hL : 2 ≤ L) (hR : R < L/2)
    (hu : R < width a p u) (k : Gauge L) :
    Agree u R 2 (matrix k x y m) (twistedMatrix p f k x y m) := by
  let v := if a then ((far u).1,p.2) else (p.1,(far u).2)
  have hc : Corner (u,false) R v := by
    rw [width_symm] at hu
    cases a <;> simp [Corner,v,width,coord,far,ringDist_opposite hL,hR] at hu ⊢ <;> exact hu
  have he : coord a v = coord a p := by cases a <;> rfl
  have hh := matrix_agree hc f k x y m
  simp only [twistedMatrix,shift_eq hf he] at hh
  exact hh

end Ribbon
end Kitaev
