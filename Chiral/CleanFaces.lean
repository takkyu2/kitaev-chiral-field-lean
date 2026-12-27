module

public import Chiral.ExteriorPair

/-!
# Repair of all faces by an exterior spin unitary
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p u : Cell L} {g k : Gauge L} {T : Obs L} {r : ℕ}

def defect (g : Gauge L) (s : Cell L) : Bit := if mismatch s g = 0 then 0 else 1

theorem face_value (hL : 2 ≤ L) (g : Gauge L) (s : Cell L) :
    W s * sector g = sign₂ (defect g s) • sector g := by
  have he : reject (W s) * sector g = mismatch s g • sector g := by
    rw [← pot_face hL]
    exact pot_proj _ _
  have hu := congrArg (fun A => A * sector g) (double_reject (W s))
  rw [add_mul,he,sub_mul,one_mul] at hu
  unfold defect
  rcases (show mismatch s g = 0 ∨ mismatch s g = 1 by unfold Paths.mismatch; split <;> simp) with hm|hm
  · rw [hm,zero_smul,zero_add,eq_comm,sub_eq_zero] at hu
    simpa [hm] using hu.symm
  rw [hm,one_smul] at hu
  rw [eq_sub_iff_add_eq,add_assoc,add_eq_left] at hu
  simpa [hm] using eq_neg_of_add_eq_zero_right hu

theorem repair_list (hu : Corner (p,false) r u) (hc : clear p r g)
    (l : List (Cell L)) (hn : l.Nodup) : ∃ T, Away p r T ∧
      ∀ s, u ≠ s → Cross T (W s) (if s ∈ l then defect g s else 0) := by
  induction l with
  | nil => exact ⟨_,Away.one _ _,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨T,ht,he⟩ := ih hl
    by_cases hh : mismatch i g = 0
    · refine ⟨T,ht,fun s hs => ?_⟩
      by_cases h : s = i
      · subst s
        simpa [hi,defect,hh] using he i hs
      simpa [h] using he s hs
    obtain ⟨U,hU,hv⟩ := Pairing.to_cell hu (v := i)
      (lt_of_not_ge (fun h => hh (hc i h)))
    refine ⟨_,hU.mul ht,fun s hs => ?_⟩
    have hf := (hv s).mul_left (he s hs)
    by_cases h : s = i
    · subst s
      simpa [δ,hs,hi,defect,hh] using hf
    simpa [δ,hs,Ne.symm h,h] using hf

theorem repair (hu : Corner (p,false) r u) (hc : clear p r g) :
    ∃ T, Away p r T ∧ ∀ s, u ≠ s → Cross T (W s) (defect g s) := by
  obtain ⟨T,ht,he⟩ := repair_list hu hc (cells L) (Finset.nodup_toList _)
  exact ⟨T,ht,fun s hs => by simpa [cells] using he s hs⟩

theorem Away.ne (h : Away p r T) (hn : sector g ≠ 0) : sector (h.change g) ≠ 0 := by
  intro hz
  rw [← h.on_sector] at hz
  apply hn
  rw [← dress_cancel' h.unit (sector g),hz]
  simp [dress]

theorem Away.repaired (hL : 2 ≤ L) (hl : Even L) (h : Away p r T) (hn : sector g ≠ 0)
    (he : ∀ s, u ≠ s → Cross T (W s) (defect g s)) : Live (h.change g) := by
  have hv (i : Cell L) (hi : i ≠ u) : W i * (T*sector g) = T*sector g := by
    have ht := (he i hi.symm).symm
    unfold Cross at ht
    rw [← mul_assoc,ht,Matrix.smul_mul,mul_assoc,face_value hL,Matrix.mul_smul,smul_smul,
      sign₂_sq,one_smul]
  have ha (i : Cell L) : W i * (T*sector g) = T*sector g := by
    by_cases hi : i = u
    · subst i
      exact last_check W_W (by rw [prod_W hl,one_mul]) hv
    exact hv i hi
  have hz := h.ne hn
  apply live_flat hL hl _ hz
  apply (Patch.flat_iff _ _).mp
  intro i
  have hw : W i * sector (h.change g) = sector (h.change g) := by
    rw [← h.on_sector,dress,← mul_assoc,ha]
  change mismatch i (h.change g) = 0
  have hf := pot_proj (mismatch i) (h.change g)
  rw [pot_face hL] at hf
  change reject (W i) * sector (h.change g) = _ at hf
  have hb := congrArg (fun A => A * sector (h.change g)) (double_reject (W i))
  rw [add_mul,hf,sub_mul,one_mul,hw,sub_self,← two_smul ℝ] at hb
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hb).resolve_left (by norm_num))).resolve_right hz


end Shell
end Kitaev
