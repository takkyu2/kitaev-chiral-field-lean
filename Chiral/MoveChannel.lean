module

public import Chiral.ClosedSlice
public import Chiral.ChannelRange

/-!
# Transferring a filter between the two Hamiltonians on all low columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H J X Y Z D P Q R V W : Op d} {B F : Frame d} {s t u a b g e f : ℝ}

theorem Protected.channel (h : Protected H D b a) (ha : a ≤ 1/2) (he : 0 < e)
    (hb : 6*e < b) (hf : Diagonalizes H F) (hg : Diagonalizes (H+D) B)
    {c : Chart H} (hm : EqualOn c (E H 1+3*e) X Y) :
    Kills H (E H 1+2*e) (Frequency.channel (H+D) B e X - Frequency.channel H F e Y) := by
  apply kills_on h.herm hf
  intro j hj
  have hj' := block_l hf j
  have hjk := h.from_old (by linarith : val H j ≤ E H 1+b) hj'
  have ht : val H j + e ≤ E H 1+3*e := by linarith
  have hr := channel_range c h.model hg he ht hjk (fun i hi =>
    h.to_old ha (by linarith : val (H+D) i < E H 1+b/2) (block_l hg i)) X
  have hs := channel_range c h.herm hf he ht hj' (fun i _ => block_l hf i) Y
  rw [sub_mul,sub_eq_zero]
  apply by_rows F
  intro i
  by_cases hi : val H i ≤ E H 1+3*e
  · have hik := congrArg star (h.from_old (by linarith : val H i ≤ E H 1+b) (block_l hf i))
    rw [star_mul,h.model.star_eq,star_smul,star_trivial (val H i),show star (pure (F i)) = pure (F i) from pure_hermitian _] at hik
    rw [← mul_assoc,← mul_assoc,Frequency.channel,Frequency.channel,
      sandwich h.model hg hik hjk,sandwich h.herm hf (block_r h.herm hf i) hj',
      hm.test h.herm (block_r h.herm hf i) hj' hi (by linarith)]
  rw [← hr,← hs,← mul_assoc _ (under _ _),← mul_assoc _ (under _ _),under_row c h.herm _ (block_r h.herm hf i),
    ite_eq_right hi,zero_mul,zero_mul]

theorem equal_narrow {c : Chart H} (h : EqualOn c t X Y) (hh : H.IsHermitian)
    (hf : Diagonalizes H F) (hs : s ≤ t) : EqualOn c s X Y :=
  equal_on c hh hf fun i j hi hj =>
    h.test hh (block_r hh hf i) (block_l hf j) (hi.trans hs) (hj.trans hs)

theorem channel_preserves (c : Chart H) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hg : 0 < g) (ht : t ≤ E H 1 + g/2) (X : Op d) :
    EqualOn c t (channel H F g X) X := by
  apply equal_on c hh hf
  intro i j hi hj
  have hv (i : Fin (Fintype.card d)) : E H 1 ≤ val H i :=
    E_mono hh (by decide) (by omega) i.isLt
  have he : |val H i-val H j| ≤ g/2 := abs_le.mpr ⟨by linarith [hv i],by linarith [hv j]⟩
  rw [channel,sandwich hh hf (block_r hh hf i) (block_l hf j),low_one hg he,one_smul]

end Iteration
end Kitaev
