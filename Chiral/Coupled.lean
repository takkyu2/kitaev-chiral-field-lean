module

public import Chiral.FluxPenalty
public import Chiral.Cube

/-!
# The full field and Heisenberg couplings in shifted exchange units
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ : ℝ}

def perturb (L : ℕ) [NeZero L] (J : ℝ) (h : Triple) : Obs L :=
  (J:ℂ) • wrong L - mag L h

def total (L : ℕ) [NeZero L] (x y J : ℝ) (h : Triple) (κ : ℝ) :=
  exactH L x y κ + perturb L J h

def fullExchange (x y J : ℝ) : Triple := fun a => exchange x y a + J

theorem original (x y J : ℝ) (h : Triple) (κ : ℝ) :
    total L x y J h κ = spinH (fullExchange x y J) J h κ L := by
  have he : absorb (fullExchange x y J) J = exchange x y := by
    funext i
    simp [fullExchange,absorb]
  rw [spinH_split,he,total,perturb,exactH,add_sub_assoc]

theorem rescale_perturb (J : ℝ) (h : Triple) {t : ℝ} (ht : 0 < t) :
    t • perturb L (J/t) (normalize t h) = perturb L J h := by
  simp only [perturb,smul_sub,mag,normalize,Finset.smul_sum,Complex.coe_smul,smul_smul,
    mul_div_cancel₀ _ ht.ne']

theorem rescale (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (ht : 0 < K 2 - J) :
    spinH K J h κ L = (K 2-J) • total L ((K 0-J)/(K 2-J)) ((K 1-J)/(K 2-J))
      (J/(K 2-J)) (normalize (K 2-J) h) (κ/(K 2-J)) := by
  rw [spinH_split,add_sub_assoc,total,smul_add,rescale_perturb J h ht,
    scale_exact (absorb K J) ht]
  rfl

theorem total_herm (hL : 2 ≤ L) (x y J : ℝ) (h : Triple) (κ : ℝ) :
    (total L x y J h κ).IsHermitian := by
  rw [original]
  exact spinH_hermitian hL _ _ _ _

theorem perturb_herm (hL : 2 ≤ L) (J : ℝ) (h : Triple) :
    (perturb L J h).IsHermitian := by
  have he := (total_herm hL 1 1 J h 0).sub (spinH_hermitian hL (exchange 1 1) 0 0 0)
  rwa [total,exactH,add_sub_cancel_left] at he

theorem flat_kill (hl : Even L) (J : ℝ) (h : Triple) :
    flat L * perturb L J h * flat L = 0 := by
  rw [perturb,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    mask_kill (wrong_charged hl),mag_zero hl,smul_zero,sub_zero]

theorem total_compress (hl : Even L) {P : Obs L} (hp : IsStarProjection P)
    (hf : flat L * P = P) (J : ℝ) (h : Triple) :
    P * total L x y J h κ * P = P * exactH L x y κ * P := by
  have hr := congrArg star hf
  rw [star_mul,show star P = P from hp.isSelfAdjoint,
    show star (flat L) = flat L from (flat_proj _).isSelfAdjoint] at hr
  have he : P * perturb L J h * P = 0 := by
    conv_lhs =>
      lhs; lhs; rw [← hr]
    conv_lhs => rhs; rw [← hf]
    rw [← mul_assoc,mul_assoc P _ (perturb _ _ _),mul_assoc P,flat_kill hl,mul_zero,zero_mul]
  rw [total,mul_add,add_mul,he,add_zero]

theorem trial (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (hm : |κ| ≤ maxMass 80) (J : ℝ) (h : Triple) :
    E (total L x y J h κ) 3 ≤ refEnergy L x y κ + slack L := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  choose P hP using sector_slice hL hl hx hy hk hm
  have hp := slices_project hP
  have hf := slices_flat hs hP
  rw [zeroFlux_eq hs] at hf
  apply upper_by_subspace (k := 2) (total_herm hs _ _ _ _ _) hp (by rw [slices_rank hs hl hP]; decide)
  rw [total_compress hl hp hf,← (slices_comm hs hP).eq,mul_assoc,hp.isIdempotentElem.eq,
    Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_le_sum
  intro g _
  by_cases hg : nflux g = 0
  · rw [(hP g).action]
    exact smul_le_smul_of_nonneg_right
      (sub_le_iff_le_add'.mp (abs_le.mp (torus_flat hL hx hy (hm.trans (maxMass_le _)) hg)).2)
      (hP g).proj.nonneg
  rw [(hP g).active (fun t => hg t.1),mul_zero,smul_zero]

end Coupled
end Kitaev
