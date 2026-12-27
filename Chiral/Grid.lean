module

public import Chiral.PhaseAverage

/-!
# Finite Fourier grid and exact norm identity for a shifted geometric sum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Grid
open ZMod Real

variable {L : ℕ} [NeZero L]

@[simp] theorem norm_root (i : ZMod L) : ‖root i‖ = 1 := stdAddChar.norm_apply i

@[simp] theorem root_zero : root (0 : ZMod L) = 1 := stdAddChar.map_zero_eq_one
theorem root_add (i j : ZMod L) : root (i+j) = root i * root j :=
  stdAddChar.map_add_eq_mul _ _
theorem root_neg (i : ZMod L) : root (-i) = star (root i) :=
  stdAddChar.map_neg_eq_conj i
theorem root_pow (i : ZMod L) (j : ℕ) : root i ^ j = root ((j : ZMod L)*i) := by
  simpa only [nsmul_eq_mul] using (stdAddChar.map_nsmul_eq_pow j i).symm

theorem orthogonal (b : ZMod L) :
    ∑ i : ZMod L, root (b*i) = if b = 0 then (L:ℂ) else 0 := by
  split
  · subst b
    simp [ZMod.card]
  next hb => exact AddChar.sum_eq_zero_of_ne_one ((isPrimitive_stdAddChar L) hb)

theorem roots_sum (a b : ℕ) (ha : a < L) (hb : b < L) :
    ∑ i : ZMod L, (root i)^a * star ((root i)^b) =
      if a = b then (L:ℂ) else 0 := by
  have he : (a : ZMod L) - (b : ZMod L) = 0 ↔ a = b := by
    rw [sub_eq_zero]
    exact ⟨fun h => by simpa [val_natCast_of_lt ha,val_natCast_of_lt hb] using (congrArg ZMod.val h),fun h => by rw [h]⟩
  simp_rw [root_pow,← root_neg,← root_add,← sub_eq_add_neg,← sub_mul]
  rw [orthogonal,if_congr he rfl rfl]

def polySum (m : ℕ) (a : ℕ → ℂ) (z : ℂ) := ∑ i ∈ Finset.range m, a i * z^i

theorem parseval {m : ℕ} (hm : m ≤ L) (a : ℕ → ℂ) :
    ∑ i : ZMod L, ‖polySum m a (root i)‖^2 = L * ∑ j ∈ Finset.range m, ‖a j‖^2 := by
  have hc (z : ℂ) : (↑(‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [hc,polySum,star_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm,Finset.sum_eq_single j]
  · have h := roots_sum j j ((Finset.mem_range.mp hj).trans_le hm)
      ((Finset.mem_range.mp hj).trans_le hm)
    rw [ite_eq_left rfl] at h
    rw [← h,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring
  · intro k hk hk'
    have h := roots_sum j k ((Finset.mem_range.mp hj).trans_le hm)
      ((Finset.mem_range.mp hk).trans_le hm)
    rw [ite_eq_right (Ne.symm hk')] at h
    rw [← mul_zero (a j * star (a k)),← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring
  · exact fun h => (h hj).elim

/-- Fourier basis on the cell torus. -/
def wave (r i : Cell L) := root (r.1*i.1) * root (r.2*i.2)
def basis (L : ℕ) [NeZero L] : Op (Cell L) := Matrix.of fun r i => wave r i / L

@[simp] theorem wave_norm (r i : Cell L) : ‖wave r i‖ = 1 := by simp [wave]

theorem wave_add (r s i : Cell L) : wave (r+s) i = wave r i * wave s i := by
  simp only [wave,Prod.fst_add,Prod.snd_add,add_mul,root_add]
  ring

theorem wave_star (r i : Cell L) : star (wave r i) = wave (-r) i := by
  simp [wave,root_neg,mul_comm]

theorem wave_orth (r : Cell L) :
    ∑ i : Cell L, wave r i = if r = 0 then (L:ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [wave,← Finset.mul_sum,← Finset.sum_mul,orthogonal]
  rcases r with ⟨r,s⟩
  by_cases hr : r = 0 <;> simp [Prod.ext_iff,hr,mul_ite,sq]

theorem basis_unit : basis L ∈ unitary (Op (Cell L)) := by
  suffices basis L * star (basis L) = 1 from ⟨mul_eq_one_comm.mp this, this⟩
  ext r s
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [basis,Matrix.of_apply,star_eq_conjTranspose,conjTranspose_apply,
    star_div₀,star_natCast,wave_star,div_mul_div_comm,← wave_add,← Finset.sum_div,
    wave_orth, ← sub_eq_add_neg, sub_eq_zero, ← sq]
  split <;> simp [NeZero.ne L]

end Grid
end Kitaev
