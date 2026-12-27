module

public import Chiral.FamilyColumn
public import Chiral.ShellScales

/-!
# Six powers of spatial localization suffice for the shell sum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w d : ℕ} {x y κ t C a b u e z : ℝ} {X Y P Z V : Obs L}
variable {B F D : Op (Pin L)}

def LocalSix (p : Cell L) (X : Obs L) (a l : ℝ) :=
  ∀ s : ℕ, ‖Propagation.loss (p,false) s X‖*((s:ℝ)+1)^6 ≤ a*l^6

theorem LocalSix.small {v : ℝ} (h : LocalSix p X a v)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hr : 8*v ≤ r) (j : ℕ) :
    ‖Propagation.loss (p,false) (radius r j/4) X‖ ≤ tiny j*a := by
  let s := radius r j/4
  have hh : 2*v*16^j ≤ (s:ℝ)+1 := by
    have hf : (r:ℝ)*16^j ≤ 4*((s:ℝ)+1) := by
      have he : r*16^j ≤ 4*(s+1) := by unfold s radius; omega
      exact_mod_cast he
    linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (16:ℝ)^j),hf]
  have he : tiny j*(2*v*16^j)^6 = v^6 := by
    rw [tiny_eq,mul_pow,← pow_mul (16:ℝ),mul_comm j,pow_mul (16:ℝ),show (16:ℝ)^6 = 2^24 by norm_num]
    field_simp
    ring
  have ht := (tiny_pos j).le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((s:ℝ)+1)^6)
  apply (h _).trans
  rw [mul_comm (tiny j) a,mul_assoc,← he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 6) ht) ha

theorem Kills.mono {H : Obs L} (h : Kills H a X) (hb : b ≤ a) :
    Kills H b X := fun v r hr => h v r (hr.trans hb)

theorem choose_slice (hL : 2^246 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ Patch.maxMass 80) :
    ∃ k : Gauge L, ∃ P, Slice k x y κ P ∧ P ≠ 0 ∧ loopEnergy k x y κ ≤ Paths.high L x y κ := by
  choose F hf using sector_slice hL hl hx hy hk hm
  obtain ⟨k,hk'⟩ := slice_exists hf (le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL) hl
  have he := (hf k).present hk'
  exact ⟨k,F k,hf k,hk',(flat_interval (le_trans (by norm_num : 32 ≤ (2:ℕ)^246) hL)
    he.1 hx hy hk hm).2⟩

end Shell
end Kitaev
