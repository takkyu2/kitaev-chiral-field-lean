module

public import Chiral.Cluster

/-!
# Exponential splitting from local indistinguishability of the three-state band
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

def Indist (P : Obs L) (i : Site L) (n : ℕ) (s : ℝ) :=
  ∀ X : Obs L, Local i n X → ∃ z : ℂ, ‖P * X * P - z • P‖ ≤ s * ‖X‖

theorem Indist.mono {P : Obs L} {k n : ℕ} (h : Indist P i n s) (hk : k ≤ n) (ht : s ≤ t) :
    Indist P i k t := by
  intro X hx
  obtain ⟨z,hz⟩ := h X (hx.move (by simpa using hk))
  exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))⟩

theorem Indist.compare {S : Obs L} {n : ℕ} (h : Indist (band D) i n s)
    (hr : InBand D R) (hs : InBand D S) (hw : Local i n W) :
    ‖mean R W - mean S W‖ ≤ 2*(s*‖W‖) := by
  obtain ⟨_,hz⟩ := h W hw
  exact Physical.compress_compare (band_proj _) hr.1 hr.2 hs.1 hs.2 hz

theorem eigen_mean (hf : Diagonalizes H F) (k : Idx d) :
    mean (pure (F k)) H = (val H k:ℂ) := by
  rw [mean,trace_mul_comm,block_l hf,← Complex.coe_smul,trace_smul,
    pure_trace,F.orthonormal.1 k,Complex.ofReal_one,one_pow,smul_eq_mul,mul_one]

theorem split (hL : 2 ≤ L) (hf : Diagonalizes V D)
    (ha : Layer V 1 a) (hs : 0 ≤ s) (hi : ∀ i, Indist (band D) i 1 s) :
    E V 3 - E V 1 ≤ 2 * a * L^2 * s := by
  have hd := five_le_dim L hL
  let k : Idx (Space L) := ⟨2,by omega⟩
  let l : Idx (Space L) := ⟨0,by omega⟩
  have hk : InBand D (pure (D k)) := band_pure _ k (by change (2:ℕ) < 3; decide)
  have hl : InBand D (pure (D l)) := band_pure _ l (by change (0:ℕ) < 3; decide)
  have he : E V 3 - E V 1 ≤ ‖mean (pure (D k)) V - mean (pure (D l)) V‖ := by
    rw [eigen_mean hf,eigen_mean hf,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  apply he.trans
  obtain ⟨T,hT,hw⟩ := ha
  rw [hT,mean_sum,mean_sum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun p _ => ((hi (p,false)).compare hk hl (hw p).loc).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw p).size hs)
      (by norm_num : (0:ℝ) ≤ 2)))).trans_eq
  simp [Cell,nsmul_eq_mul,sq]
  ring

end Thermal
end Kitaev
