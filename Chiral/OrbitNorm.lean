module

public import Chiral.Orbit

/-!
# A contractive local lift by the exterior Pauli orbit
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

def Diagonal (X : Obs L) := ∀ g, Commute (sector g) X

theorem diagonal_norm (hd : Diagonal X) (ha : 0 ≤ a)
    (hh : ∀ g, ‖sector g * X * sector g‖ ≤ a) : ‖X‖ ≤ a := by
  rw [square_bound ha]
  have he : (∑ g : Gauge L, sector g) = 1 := (loop_checks L).joint_sum
  conv_lhs => rw [← mul_one (star X * X),← he,Finset.mul_sum]
  rw [← he,Finset.smul_sum]
  apply Finset.sum_le_sum
  intro g _
  have hp := sector_proj g
  have hs : sector g * X * sector g = X * sector g := by
    rw [(hd g).eq,mul_assoc,hp.isIdempotentElem.eq]
  have hv := congrArg star (hd g).eq.symm
  rw [star_mul,star_mul,hp.isSelfAdjoint.star_eq] at hv
  have ht := bound_sector (a := a) hp (show X * sector g * sector g = X * sector g by
    rw [mul_assoc,hp.isIdempotentElem.eq]) (by rw [← hs]; exact hh g)
  rw [star_mul,hp.isSelfAdjoint.star_eq,hv,mul_assoc (star X),← mul_assoc (sector g),hs,← mul_assoc] at ht
  exact ht

theorem carry_in (he : compressAt k X = X) (p : Cell L) (r : ℕ) (g : Gauge L) :
    compressAt g (carry p r k g X) = carry p r k g X := by
  unfold carry
  split
  next h =>
    obtain ⟨hu,hv⟩ := h.choose_spec
    have hh := congrArg (dress h.choose) he
    rw [compressAt,dress_mul hu.unit,dress_mul hu.unit,hv] at hh
    exact hh
  simp [compressAt]

theorem carry_norm (p : Cell L) (r : ℕ) (k g : Gauge L) (X : Obs L) : ‖carry p r k g X‖ ≤ ‖X‖ := by
  unfold carry
  split
  next h => exact (norm_dress h.choose_spec.1.unit _).le
  simp

theorem corner_left (he : compressAt k X = X) : sector k * X = X := by
  conv_lhs => rw [← he,compressAt,← mul_assoc,← mul_assoc,(sector_proj _).isIdempotentElem.eq]
  exact he

theorem corner_right (he : compressAt k X = X) : X * sector k = X := by
  conv_lhs => rw [← he,compressAt,mul_assoc (sector k * X),(sector_proj _).isIdempotentElem.eq]
  exact he

theorem orbit_cols (he : compressAt k X = X) (p : Cell L) (r : ℕ) (g : Gauge L) :
    sector g * orbit p r k X = carry p r k g X ∧ orbit p r k X * sector g = carry p r k g X := by
  rw [orbit,Finset.mul_sum,Finset.sum_mul]
  constructor
  · rw [Finset.sum_eq_single g]
    · exact corner_left (carry_in he _ _ _)
    · intro i _ hi
      rw [← corner_left (carry_in he p r i),← mul_assoc,
        show sector g * sector i = 0 from (loop_checks _).joint_orthogonal hi.symm,zero_mul]
    simp
  rw [Finset.sum_eq_single g]
  · exact corner_right (carry_in he _ _ _)
  · intro i _ hi
    rw [← corner_right (carry_in he p r i),mul_assoc,
      show sector i * sector g = 0 from (loop_checks _).joint_orthogonal hi,mul_zero]
  simp

theorem orbit_diag (he : compressAt k X = X) (p : Cell L) (r : ℕ) :
    Diagonal (orbit p r k X) :=
  fun g => (orbit_cols he p r g).1.trans (orbit_cols he p r g).2.symm

theorem orbit_value (he : compressAt k X = X) (p : Cell L) (r : ℕ) (g : Gauge L) :
    compressAt g (orbit p r k X) = carry p r k g X := by
  rw [compressAt,(orbit_cols he _ _ _).1,corner_right (carry_in he _ _ _)]

theorem orbit_norm (he : compressAt k X = X) (p : Cell L) (r : ℕ) :
    ‖orbit p r k X‖ ≤ ‖X‖ := by
  apply diagonal_norm (orbit_diag he p r) (norm_nonneg _)
  intro g
  change ‖compressAt g _‖ ≤ _
  rw [orbit_value he]
  exact carry_norm _ _ _ _ _

theorem orbit_star (p : Cell L) (r : ℕ) (k : Gauge L) (hh : star X = X) :
    star (orbit p r k X) = orbit p r k X := by
  rw [orbit,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold carry
  split <;> simp only [Matter.dress_star,hh,star_zero]

end Soft
end Kitaev
