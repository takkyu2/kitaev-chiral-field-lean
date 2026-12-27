module

public import Chiral.SpokeArithmetic

/-!
# Read integer squared norms, sparse pairings and the head in a mixed vacuum
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {D : Ladder d} {x y z w j k : Col} {n m i : ℕ}

def shadow (D : Ladder d) (x : Col) := (multiple:ℝ)⁻¹ • ket D x

theorem m_pos : 0 < (multiple:ℝ) := by norm_num [multiple,base]

theorem power_read (hr : State R) (hf : Moving radialChain T R P D)
    (hx : valid 0 x = true) {a b : ℤ} (hb : 0 < (b:ℝ))
    (h : powerCheck x a b = true) :
    gram R 1 (shadow D x) (shadow D x) ≤ ((a:ℝ)/b)^2 := by
  simp only [powerCheck,decide_eq_true_eq] at h
  have he : (b:ℝ)^2 * (square x:ℝ) ≤ ((a:ℝ)*multiple*scale)^2 := by exact_mod_cast h
  rw [shadow,ket,gram_real,gram_real',gram_real,gram_real',gr_square hr hf hx]
  have hu := m_pos
  have hv := scale_pos
  field_simp
  linarith only [he]

theorem dot_read (hr : State R) (hf : Moving radialChain T R P D)
    (hx : valid 0 x = true) (hy : valid 0 y = true) {lo : ℤ} (h : valueCheck x y lo = true) :
    2*gram R 1 (ket D x) (shadow D y) ∈ Set.Icc ((lo:ℝ)/10^6) (((lo:ℝ)+1)/10^6) := by
  simp only [valueCheck,decide_eq_true_eq] at h
  have he : (lo:ℝ)*((multiple:ℝ)*scale^2) ≤ 2*10^6*(dot x y:ℝ) ∧
      2*10^6*(dot x y:ℝ) ≤ ((lo:ℝ)+1)*((multiple:ℝ)*scale^2) := by exact_mod_cast h
  rw [shadow,ket,ket,gram_real,gram_real',gram_real',gram_dot hr hf hx hy]
  have hu := m_pos
  have hv := scale_pos
  constructor <;> field_simp <;> linarith only [he]

theorem scalar_read (hr : State R) (hf : Moving radialChain T R P D)
    (hx : valid 0 x = true) (hc : headCheck x = true) :
    -2 * Wick.scalar R (ket D x) ∈ Set.Icc (-23987625/10^6) (-23987624/10^6) := by
  simp only [headCheck,decide_eq_true_eq] at hc
  have he : -23987625*(scale:ℝ) ≤ -2*10^6*(emptyKey x:ℝ) ∧
    -2*10^6*(emptyKey x:ℝ) ≤ -23987624*(scale:ℝ) := by exact_mod_cast hc
  rw [show Wick.scalar R (ket D x) = gram R 1 1 (ket D x) by simp [Wick.scalar,gram],
    ket,gram_real',gr_head hr hf hx]
  have hv := scale_pos
  constructor <;> field_simp <;> linarith only [he]

end Defect.Spokes
end Kitaev
