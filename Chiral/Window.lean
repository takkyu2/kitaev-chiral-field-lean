module

public import Chiral.Slice

/-!
# The three-dimensional vacuum projector in the full spin Hilbert space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Bloch Patch
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {x y κ : ℝ} {P : Gauge L → Obs L}

theorem slices_orthogonal (hs : ∀ g, Slice g x y κ (P g)) {g k : Gauge L} (hne : g ≠ k) :
    P g * P k = 0 := by
  rw [← (hs g).right,← (hs k).support,mul_assoc,← mul_assoc (sector g),
    show sector g * sector k = 0 from (loop_checks L).joint_orthogonal hne,zero_mul,mul_zero]

theorem slices_project (hs : ∀ g, Slice g x y κ (P g)) : IsStarProjection (∑ g, P g) := by
  constructor
  · change (∑ g, P g) * _ = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum,Finset.sum_eq_single g]
    · exact (hs g).proj.isIdempotentElem.eq
    · exact fun k _ hk => slices_orthogonal hs hk.symm
    simp
  change star _ = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun g _ => (hs g).proj.isSelfAdjoint

theorem slices_rank (hL : 2 ≤ L) (hl : Even L) (hs : ∀ g, Slice g x y κ (P g)) :
    (∑ g, P g).rank = 3 := by
  have hp := slices_project hs
  have ht := trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq
  rw [trace_sum] at ht
  simp_rw [fun g => (hs g).dim] at ht
  rw [surviving_trace hL hl] at ht
  exact_mod_cast ht.symm

theorem slices_lower (hs : ∀ g, Slice g x y κ (P g)) :
    low L x y κ • (1:Obs L) + bulkGap x y κ • (1-∑ g, P g) ≤ exactH L x y κ := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun g _ => (hs g).lower
  rwa [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,Finset.sum_sub_distrib,
    ← Finset.mul_sum,show ∑ g : Gauge L, sector g = 1 from (loop_checks _).joint_sum,
    mul_one] at he

theorem slices_upper (hs : ∀ g, Slice g x y κ (P g)) :
    exactH L x y κ * (∑ g, P g) ≤ high L x y κ • (∑ g, P g) := by
  rw [Finset.mul_sum,Finset.smul_sum]
  exact Finset.sum_le_sum fun g _ => (hs g).upper

theorem slices_comm (hL : 2 ≤ L) (hs : ∀ g, Slice g x y κ (P g)) :
    Commute (exactH L x y κ) (∑ g, P g) := by
  apply Commute.sum_right
  intro g _
  have he := congrArg star (hs g).action
  have hh : star (exactH L x y κ) = exactH L x y κ := (spinH_hermitian hL _ _ _ _).eq
  rw [star_mul,star_smul,star_trivial (loopEnergy g x y κ),show star (P g) = P g from (hs g).proj.isSelfAdjoint,
    hh] at he
  exact (hs g).action.trans he.symm

theorem slices_flat (hL : 2 ≤ L) (hs : ∀ g, Slice g x y κ (P g)) :
    zeroFlux L * (∑ g, P g) = ∑ g, P g := by
  rw [zeroFlux_eq hL,Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => (hs g).flat hL

end Paths

namespace Physical
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A P : Op d} {a b m : ℝ}

/-- A trial subspace and bounds against its orthogonal complement. -/
structure Window (A P : Op d) (a b m : ℝ) : Prop where
  herm : A.IsHermitian
  proj : IsStarProjection P
  rank : P.rank = 3
  comm : Commute A P
  lower : a • (1:Op d) + m • (1-P) ≤ A
  upper : A * P ≤ b • P

theorem Window.third (h : Window A P a b m) : E A 3 ≤ b := by
  apply upper_by_subspace (k := 2) h.herm h.proj (by rw [h.rank]; decide)
  rw [← h.comm.eq,mul_assoc,h.proj.isIdempotentElem.eq]
  exact h.upper

theorem Window.off (h : Window A P a b m) :
    (a+m) • (1-P) ≤ (1-P)*A*(1-P) := by
  have he := compress_mono h.lower (isHermitian_iff_isSelfAdjoint.mpr h.proj.one_sub.isSelfAdjoint)
  rwa [mul_add,add_mul,compress_scalar h.proj.one_sub,Matrix.mul_smul,Matrix.smul_mul,
    h.proj.one_sub.isIdempotentElem.eq,h.proj.one_sub.isIdempotentElem.eq,← add_smul] at he

theorem Window.fourth (h : Window A P a b m) (hd : 4 ≤ Fintype.card d) :
    a + m ≤ E A 4 :=
  lower_by_subspace h.herm h.proj (by rw [h.rank]; decide) hd h.off

theorem Window.first (h : Window A P a b m) (hm : 0 ≤ m) : a ≤ E A 1 := by
  have he := (le_add_of_nonneg_right (smul_nonneg hm h.proj.one_sub.nonneg)).trans h.lower
  have hh : 1 ≤ Fintype.card d := by
    have ht := rank_le_card_width P
    rw [h.rank] at ht
    omega
  have hp : IsStarProjection (0:Op d) := ⟨by change (0:Op d) * 0 = 0; simp,star_zero _⟩
  apply lower_by_subspace h.herm hp (by simp) hh
  simpa using he

end Physical

namespace Paths
open Physical Bloch Patch

theorem exact_window {L : ℕ} [NeZero L] {x y κ : ℝ}
    (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (hm : |κ| ≤ maxMass 80) :
    ∃ P, Window (exactH L x y κ) P (low L x y κ) (high L x y κ) (bulkGap x y κ) ∧
      zeroFlux L * P = P := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  choose V hv using sector_slice hL hl hx hy hk hm
  exact ⟨_,⟨spinH_hermitian hs _ _ _ _,slices_project hv,slices_rank hs hl hv,
    slices_comm hs hv,slices_lower hv,slices_upper hv⟩,slices_flat hs hv⟩

end Paths
end Kitaev
