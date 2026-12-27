module

public import Chiral.FieldWick

/-!
# Energy above the lowest state and the error due to the band width
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Excitation
open Filter Majorana Swap Shell Paths Matter Bloch Coupled Frequency Thermal
open scoped MatrixOrder

open Topology
variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P R : Op d} {F : Frame d}
variable {g u s t w : ℝ} {z : ℂ}

theorem energy_action (hf : Diagonalizes H F) (i : Idx d) :
    aboveFirst H *ᵥ (F i).ofLp = (E H (i.val+1) - E H 1) • (F i).ofLp := by
  rw [aboveFirst,Matrix.sub_mulVec,hf.real_action,Matrix.smul_mulVec,one_mulVec,sub_smul]

theorem floor (hh : H.IsHermitian) (hf : Diagonalizes H F) (hg : g ≤ E H 4 - E H 3) :
    g • (1-band F) ≤ aboveFirst H := by
  rw [← sub_nonneg]
  apply diagonal_nonneg F
  intro i
  have he := E_mono hh (by decide : 1 ≤ 1) (Nat.succ_pos i.val) i.isLt
  rw [Matrix.sub_mulVec,energy_action hf,Matrix.smul_mulVec,Matrix.sub_mulVec,one_mulVec,band_action]
  split
  · exact ⟨_,sub_nonneg.mpr he,by rw [sub_self,smul_zero,sub_zero]⟩
  next hi =>
    have h₁ := E_mono hh (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) (by omega)
    have h₂ := E_mono hh (by decide : 1 ≤ 4) (by omega) i.isLt
    exact ⟨E H (i.val+1)-E H 1-g,by linarith only [hg,h₁,h₂],by rw [sub_zero,← sub_smul]⟩

theorem narrow (hh : H.IsHermitian) (hf : Diagonalizes H F) (hd : 4 ≤ Fintype.card d)
    (hw : E H 3 - E H 1 ≤ w) : ‖aboveFirst H * band F‖ ≤ w := by
  let v := fun i : Idx d => if i.val < 3 then E H (i.val+1) - E H 1 else 0
  have he : aboveFirst H * band F = spectral F v := by
    apply frame_ext F
    intro i
    have h : spectral F v *ᵥ (F i).ofLp = v i • (F i).ofLp := by
      simp [spectral,sum_mulVec,Matrix.smul_mulVec,pure_action_frame,smul_ite]
    rw [h,← mulVec_mulVec,band_action]
    unfold v
    split
    · exact energy_action hf _
    simp
  have h₃ : 3 ≤ Fintype.card d := by omega
  have hn : 0 ≤ w := (sub_nonneg.mpr (E_mono hh (by decide : 1 ≤ 1)
    (by decide : 1 ≤ 3) h₃)).trans hw
  rw [he]
  apply spectral_le F hn
  intro i
  unfold v
  split
  next hi =>
    rw [abs_of_nonneg (sub_nonneg.mpr (E_mono hh (by decide : 1 ≤ 1) (Nat.succ_pos _) i.isLt))]
    exact (sub_le_sub (E_mono hh (Nat.succ_pos _) hi h₃) le_rfl).trans hw
  simpa using hn

end Excitation
end Kitaev
