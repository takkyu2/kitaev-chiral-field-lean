module

public import Chiral.RouteDecay

/-!
# Two Lipschitz spatial profiles for transport from the reference Hamiltonian
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ} {C : Obs L → Prop}

def height (i : Site L) (n : ℕ) (p : Cell L) := min n (3*n - rad i.1 p)
def ramp (i : Site L) (n : ℕ) (p : Cell L) := (height i n p : ℝ) / n

omit [NeZero L] in
theorem ramp_range (i : Site L) (hn : 0 < n) (p : Cell L) : ramp i n p ∈ Set.Icc (0:ℝ) 1 := by
  rw [ramp]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by unfold height; exact_mod_cast min_le_left n (3*n - rad i.1 p))⟩

theorem ramp_lipschitz (i : Site L) (n : ℕ) (p q : Cell L) :
    ((height i n p):ℝ) - height i n q ≤ rad p q := by
  rw [sub_le_iff_le_add]
  have he := rad_triangle i.1 p q
  exact_mod_cast (show height i n p ≤ rad p q + height i n q by unfold height; omega)

theorem slow_ramp (i : Site L) (hL : 64 ≤ L) : Slow (ramp i (L/32)) := by
  let k := L/32
  have hn : 0 < k := by unfold k; omega
  refine ⟨ramp_range i hn,?_⟩
  intro p q
  have hu := ramp_lipschitz i k p q
  have hv := ramp_lipschitz i k q p
  rw [rad_symm q p,← neg_sub] at hv
  have hw := abs_le.mpr ⟨neg_le.mp hv,hu⟩
  have hs : (L:ℝ) ≤ 64*k := by exact_mod_cast (show L ≤ 64*k by unfold k; omega)
  rw [ramp,ramp,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (L/32) : (0:ℝ) ≤ ((L/32:ℕ):ℝ)),
    ← mul_div_assoc,div_le_iff₀ (show 0 < ((L/32:ℕ):ℝ) by exact_mod_cast hn)]
  exact (mul_le_mul hs hw (abs_nonneg _) (by positivity)).trans_eq (by unfold k; ring)

def rise (w : Cell L → ℝ) (t : ℝ) (p : Cell L) := t*w p
def finish (w : Cell L → ℝ) (t : ℝ) (p : Cell L) := w p + t*(1-w p)

omit [NeZero L] in
theorem Slow.rise {w : Cell L → ℝ} (hw : Slow w) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Slow (Thermal.rise w t) := by
  refine ⟨fun p => ⟨mul_nonneg ht.1 (hw.1 p).1,
    (mul_le_of_le_one_left (hw.1 p).1 ht.2).trans (hw.1 p).2⟩,?_⟩
  intro p q
  rw [Thermal.rise,Thermal.rise,← mul_sub,abs_mul,abs_of_nonneg ht.1]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2)
    (Nat.cast_nonneg _)) (hw.2 p q)

omit [NeZero L] in
theorem Slow.finish {w : Cell L → ℝ} (hw : Slow w) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Slow (Thermal.finish w t) := by
  refine ⟨?_,?_⟩
  · intro p
    have h := sub_nonneg.mpr (hw.1 p).2
    exact ⟨add_nonneg (hw.1 p).1 (mul_nonneg ht.1 h),
      (add_le_add_right (mul_le_of_le_one_left h ht.2) _).trans_eq (by ring)⟩
  intro p q
  rw [show Thermal.finish w t p - Thermal.finish w t q =
    (1-t)*(w p-w q) by unfold Thermal.finish; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)) (Nat.cast_nonneg _)) (hw.2 p q)

end Thermal
end Kitaev
