module

public import Chiral.OrbitNorm
public import Chiral.TransportedLow
public import Chiral.LocalSum

/-!
# Reassembling low-energy compressions with the same error in all sectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

variable {d : Chart (exactH L x y κ)}

theorem part_floor (hL : 2 ≤ L) (hY : lowPart d u g ≠ 0) : loopEnergy g x y κ ≤ u := by
  by_contra! he
  apply hY
  apply under_kill
  intro v z hz hv
  by_contra hn
  have ha : form leg (matrix g x y κ) *ᵥ (sector g *ᵥ v) = z • (sector g *ᵥ v) := by
    rw [mulVec_mulVec,form_exact hL,(Frequency.spin_sector hL g x y κ).eq,← mulVec_mulVec,
      hv,Matrix.mulVec_smul]
  have hh : 0 ≤ z - loopEnergy g x y κ := by
    apply eigen_nonneg (sub_nonneg.mpr ((legs L).vacuum_bound
      (matrix_star g x y κ) (matrix_skew _ _ _ _))) hn
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,ha,sub_smul]
    rfl
  linarith

theorem part_flat (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y) (hk : |κ| ≤ Patch.maxMass 80)
    (hu : u < refEnergy L x y κ + 1/400000) (hY : lowPart d u g ≠ 0) :
    nflux g = 0 := by
  by_contra hg
  have hh := part_floor (by omega) hY
  have ht : (nflux g:ℝ)/400000 ≤ loopEnergy g x y κ - refEnergy L x y κ :=
    Patch.flux_cost hx hy hk hL (fun i => g (i,false)) (fun i => g (i,true))
      (Nat.one_le_iff_ne_zero.mpr hg)
  have hi : (1:ℝ) ≤ nflux g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
  linarith

theorem clear_flat (hg : nflux g = 0) (p : Cell L) (s : ℕ) : Shell.clear p s g :=
  fun q _ => (Patch.flat_iff (fun i => g (i,false)) (fun i => g (i,true))).mpr hg q

theorem part_out (hL : 2 ≤ L) (d : Chart (exactH L x y κ)) (u : ℝ) (g : Gauge L) :
    lowPart d u g * sector g = lowPart d u g := by
  have he := congrArg star (part_in d u g)
  rwa [star_mul,(part_proj hL d u g).isSelfAdjoint.star_eq,(sector_proj _).isSelfAdjoint.star_eq] at he

theorem part_separate (hL : 2 ≤ L) (hl : Even L) (hx : Local (p,false) r X)
    (hr : r < L/2) (hg : nflux g = 0) (hk : nflux k = 0) (hne : g ≠ k)
    (d : Chart (exactH L x y κ)) (u : ℝ) : lowPart d u g * X * lowPart d u k = 0 := by
  have he := clean_cancel hL hl hx (s := r+2) le_rfl hr (clear_flat hg _ _) (clear_flat hk _ _) hne
  rw [← part_out hL d u g,← part_in d u k]
  have ht := congrArg (fun A => lowPart d u g * A * lowPart d u k) he
  simpa only [mul_assoc,mul_zero,zero_mul] using ht

theorem all_parts (hL : 2 ≤ L) (hl : Even L) (hX : Local (p,false) r X)
    (hr : r < L/2) (hf : ∀ g, lowPart d u g ≠ 0 → nflux g = 0)
    (ha : 0 ≤ a) (hb : ∀ g, lowPart d u g ≠ 0 → ‖lowPart d u g * X * lowPart d u g‖ ≤ a) :
    ‖under d u * X * under d u‖ ≤ a := by
  have hh (g k) (hne : g ≠ k) : lowPart d u g * X * lowPart d u k = 0 := by
    by_cases hg : lowPart d u g = 0
    · simp [hg]
    by_cases hk : lowPart d u k = 0
    · simp [hk]
    exact part_separate hL hl hX hr (hf _ hg) (hf _ hk) hne d u
  have ht (g) : sector g * (under d u * X * under d u) = lowPart d u g * X * lowPart d u g := by
    have he : ∑ k, lowPart d u k = under d u := by
      simp only [lowPart,← Finset.sum_mul,show ∑ k : Gauge L, sector k = 1 from (loop_checks _).joint_sum,one_mul]
    rw [← mul_assoc,← mul_assoc]
    conv_lhs => rhs; rw [← he]
    rw [Finset.mul_sum,Finset.sum_eq_single g]
    · rfl
    · exact fun k _ hk => hh g k hk.symm
    simp
  have hv (g) : (under d u * X * under d u) * sector g = lowPart d u g * X * lowPart d u g := by
    have he : ∑ k, lowPart d u k = under d u := by
      simp only [lowPart,← Finset.sum_mul,show ∑ k : Gauge L, sector k = 1 from (loop_checks _).joint_sum,one_mul]
    rw [mul_assoc,← (part_comm hL d u g).eq]
    conv_lhs => lhs; lhs; rw [← he]
    rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_eq_single g]
    · rfl
    · exact fun k _ hk => hh k g hk
    simp
  apply diagonal_norm (fun g => (ht g).trans (hv g).symm) ha
  intro g
  rw [ht,mul_assoc,part_out hL]
  by_cases hg : lowPart d u g = 0
  · simpa [hg] using ha
  exact hb _ hg

end Soft
end Kitaev
