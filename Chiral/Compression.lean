module

public import Chiral.Microscopic

/-!
# Compression of the full exchange and field perturbations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

variable {L : ℕ} [NeZero L]

theorem wrong_pair_zero (hl : Even L) (r : Cell L) {a b : Axis} (h : a ≠ b) :
    flat L * pair (bond L r a) b * flat L = 0 := by
  apply mask_kill (m := quadMask hl)
  simpa only [ite_eq_right h] using exchange_cross hl r a b

theorem field_zero (hl : Even L) (i : Site L) (a : Axis) :
    flat L * σ i a * flat L = 0 := by
  have h := field_cross hl i a (a+1)
  rw [ite_eq_right (show a ≠ a+1 by fin_cases a <;> decide)] at h
  exact mask_kill h

def absorb (K : Triple) (J : ℝ) : Triple := fun a => K a - J

def wrong (L : ℕ) [NeZero L] : Obs L :=
  ∑ r : Cell L, ∑ a : Axis, ∑ b : Axis, if a = b then 0 else pair (bond L r a) b

def component (L : ℕ) [NeZero L] (a : Axis) : Obs L := ∑ i : Site L, σ i a

def mag (L : ℕ) [NeZero L] (h : Triple) := ∑ a : Axis, (h a : ℂ) • component L a

theorem spinH_field (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    spinH K J h κ L = spinH K J 0 κ L - mag L h := by
  rw [spinH, spinH, H, H, mag]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, sub_zero,
    component, Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Site L)))]
  abel

theorem exchange_split :
    (∑ r : Cell L, ∑ a : Axis, ∑ b : Axis, pair (bond L r a) b) =
      (∑ r : Cell L, ∑ a : Axis, pair (bond L r a) a) + wrong L := by
  unfold wrong
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : pair (bond L r a) a =
      ∑ b : Axis, if a = b then pair (bond L r a) b else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split <;> simp

theorem spinH_split (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    spinH K J h κ L = spinH (absorb K J) 0 0 κ L + (J : ℂ) • wrong L - mag L h := by
  rw [spinH_field, spinH, spinH, H, H, exchange_split, smul_add]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, sub_zero,
    add_zero, absorb, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  abel

section
variable {d α : Type} [Fintype d] [Fintype α] {s : Bit} {B : Op d}

theorem cross_sum_left {f : α → Op d} (h : ∀ i, Cross (f i) B s) :
    Cross (∑ i, f i) B s := by
  unfold Cross at *
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, h]
end

theorem wrong_charged (hl : Even L) : Cross (wrong L) (mask (quadMask hl)) 1 := by
  unfold wrong
  refine cross_sum_left fun r => cross_sum_left fun a => cross_sum_left fun b => ?_
  split
  · simp
  next h => simpa only [ite_eq_right h] using exchange_cross hl r a b

theorem component_cross (hl : Even L) (a b : Axis) :
    Cross (component L a) (mask (linearMask hl b)) (if a = b then 0 else 1) :=
  cross_sum_left fun i => field_cross hl i a b

theorem mag_zero (hl : Even L) (h : Triple) : flat L * mag L h * flat L = 0 := by
  simp only [mag, component, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, field_zero hl, Finset.sum_const_zero, smul_zero]

theorem base_W (K : Triple) (κ : ℝ) (s : Cell L) :
    Commute (spinH K 0 0 κ L) (W s) :=
  (pure_Kitaev_W K s).sub_left ((chirality_W _ s).smul_left _)

theorem base_flat (K : Triple) (κ : ℝ) : Commute (spinH K 0 0 κ L) (flat L) :=
  vacuum_commute fun s _ => base_W K κ s

theorem flat_compression (hl : Even L) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    flat L * spinH K J h κ L * flat L = spinH (absorb K J) 0 0 κ L * flat L := by
  rw [spinH_split, mul_sub, sub_mul, mag_zero hl, sub_zero, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, mask_kill (wrong_charged hl), smul_zero, add_zero,
      (base_flat _ _).symm.eq, mul_assoc, (flat_proj _).isIdempotentElem.eq]

/-- Transport either color of flux to the origin. The extra y spin
connects the two checkerboard classes. -/
theorem flux_pair_unitary (hl : Even L) (i : Cell L) :
    ∃ U ∈ unitary (Obs L), ∀ r, Cross U (W r) (δ r i + δ r 0) := by
  obtain ⟨p,hp,hc⟩ := one_omitted hl i
  obtain ⟨U,hu,ha,hw⟩ := transport_colour hl hc
  have ht (r : Cell L) : Cross U (W r) (δ r i + δ r p) :=
    (hw r).mul_right_comm ((ha _).mul_right (ha _))
  rcases hp with rfl | rfl
  · exact ⟨U,hu,ht⟩
  refine ⟨U * sa ex 1, (unitary _).mul_mem hu (σ_unitary _ _), fun r => ?_⟩
  have he := sa_y_W (ex : Cell L) r
  have hs : δ ex (r+ex) = δ (0 : Cell L) r := by
    rw [← δ_shift 0 r ex,zero_add]
  rw [hs,δ_symm ex r,δ_symm 0 r] at he
  have h := (ht r).mul_left he
  rwa [add_assoc, ← add_assoc (δ r ex), bit_pair, zero_add] at h

theorem flat_rank (hL : 2 ≤ L) (hl : Even L) :
    (flat L).rank = 2^(L^2 + 1) := by
  let l := (Finset.univ.erase (0 : Cell L)).toList
  have hh : vacuum l W = flat L := by
    have hm (s : Cell L) : W s * vacuum l W = vacuum l W := by
      by_cases he : s = 0
      · subst s
        have hp : ((0 : Cell L) :: l).Perm (cells L) := by
          apply (List.perm_ext_iff_of_nodup
            (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)
            (Finset.nodup_toList _)).mpr
          intro i
          by_cases hi : i = 0 <;> simp [hi]
        have h := (word_perm hp (fun _ _ _ _ => W_W _ _)).trans (prod_W hl)
        rw [word_cons] at h
        have hw := congrArg (· * vacuum l W) h
        rw [mul_assoc, word_fixed (fun _ hi => (flux_checks _).fixed hi),one_mul] at hw
        exact hw
      exact (flux_checks L).fixed (by simp [l,he])
    exact vacuum_ext (flux_checks _) (flux_checks _)
      (fun r _ => (flux_checks _).fixed (mem_cells r)) (fun r _ => hm r)
  have hg (i : Cell L) (hi : i ∈ l) : ∃ U ∈ unitary (Obs L),
      Cross U (W i) 1 ∧ ∀ j ∈ l, j ≠ i → Commute U (W j) := by
    have hn : i ≠ 0 := by simpa [l] using hi
    obtain ⟨U,hu,hc⟩ := flux_pair_unitary hl i
    refine ⟨U,hu, by simpa [δ,hn] using hc i,fun j hj hj' => ?_⟩
    have hj0 : j ≠ 0 := by simpa [l] using hj
    simpa [δ,hj',hj0] using hc j
  have ht := checks_trace W (Finset.nodup_toList _) hg
  have hlen : l.length = L^2-1 := by
    simp [l, Finset.card_erase_of_mem, Cell, ZMod.card, sq]
  have hr := trace_projector (isHermitian_iff_isSelfAdjoint.mpr
    (flat_proj L).isSelfAdjoint) (flat_proj L).isIdempotentElem
  rw [hh, hlen, hr, card_space, Nat.cast_pow, Nat.cast_ofNat] at ht
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (show (2 : ℂ)^(L^2-1) ≠ 0 by positivity)
  rw [ht,Nat.cast_pow,Nat.cast_ofNat,← pow_add,
    show L^2-1+(L^2+1) = 2*L^2 by
      have : 1 ≤ L^2 := by nlinarith
      omega]

end Kitaev
