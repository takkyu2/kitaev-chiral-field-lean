module

public import Chiral.AffineLevels

/-!
# Exact spectral cutoff and vanishing on the three-state sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {i j k n : ℕ}
variable {H K D A X Y P Q R U V : Op d} {F G : Frame d}
variable {a b c e f g m r s t u v w ε : ℝ}

theorem channel_cross (hh : H.IsHermitian) (hf : Diagonalizes H F) (hg : 0 < g)
    (hs : g ≤ E H 4-E H 3) (X : Op d) :
    (1-band F)*channel H F g X*band F = 0 := by
  apply by_blocks F
  intro i j
  rw [← mul_assoc,← mul_assoc,mul_sub,mul_one,mul_first,mul_assoc _ (band F),first_mul,mul_zero,zero_mul]
  split
  · rw [sub_self,zero_mul,zero_mul]
  next hi =>
    rw [sub_zero]
    split
    next hj =>
      rw [channel,sandwich hh hf (block_r hh hf i) (block_l hf j),
        low_zero hg ((apart hh hs hj hi).trans (le_abs_self _)),zero_smul]
    rw [mul_zero]

theorem kill_complement (hh : H.IsHermitian) (hf : Diagonalizes H F) (ht : E H 1+2*g < E H 4)
    (hX : X*band F = 0) : Kills H (E H 1+2*g) X := by
  apply kills_on hh hf
  intro i hi
  have hv : i.val < 3 := by
    by_contra hn
    exact ht.not_ge ((E_mono hh (by decide : 1 ≤ 4) (by omega) i.isLt).trans hi)
  have he := congrArg (fun Y => Y*pure (F i)) hX
  rwa [mul_assoc,first_mul,ite_eq_left hv,zero_mul] at he

theorem same_band (h : Protected H D b a) (ha : a ≤ 1/2)
    (hf : Diagonalizes H F) (hk : Diagonalizes (H+D) G)
    (h₁ : E H 3 ≤ E H 1+b) (h₂ : E (H+D) 3 < E H 1+b/2)
    (h₃ : E H 3 < E (H+D) 4) (h₄ : E (H+D) 3 < E H 4) : band F = band G := by
  apply by_rows G
  intro i
  apply by_columns F
  intro j
  rw [mul_assoc,mul_first,first_mul]
  by_cases hi : i.val < 3
  · rw [ite_eq_left hi]
    split
    · rfl
    next hj =>
      rw [mul_zero]
      have he : val (H+D) i ≤ E (H+D) 3 := E_mono h.model (Nat.succ_pos _) hi (by omega)
      have hg : E H 4 ≤ val H j := E_mono h.herm (by decide) (by omega) j.isLt
      have hr := congrArg star (h.to_old ha (he.trans_lt h₂) (block_l hk i))
      rw [star_mul,h.herm.star_eq,star_smul,star_trivial (val (H+D) i),
        (pure_hermitian _).star_eq] at hr
      exact (separated hr (block_l hf j) (by linarith)).symm
  rw [ite_eq_right hi,zero_mul]
  split
  next hj =>
    have hv : val H j ≤ E H 3 := E_mono h.herm (Nat.succ_pos _) hj (by omega)
    have hu : E (H+D) 4 ≤ val (H+D) i := E_mono h.model (by decide) (by omega) i.isLt
    exact separated (block_r h.model hk i) (h.from_old (hv.trans h₁) (block_l hf j)) (by linarith)
  rw [mul_zero]

end FinalStep
end Kitaev
