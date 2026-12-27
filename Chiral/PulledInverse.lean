module

public import Chiral.Pull

/-!
# The positive shifted inverse in zero flux
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

variable {A R : Obs L}

theorem spin_face (i : Site L) (a : Axis) (s : Cell L) :
    Cross (σ i a) (W s) (charge (δ s) i a) := by
  have he (r p : Cell L) : δ s (r-p) = δ r (s+p) := by simp [δ,eq_sub_iff_add_eq,eq_comm]
  rcases i with ⟨r,u⟩
  cases u <;> fin_cases a <;> simp only [charge,endpoints,ite_true,Bool.false_eq_true,ite_false,he]
  · change Cross (sa r 0) (W s) (δ r (s+0) + δ r (s+ey))
    rw [add_zero]; exact sa_x_W r s
  · change Cross (sa r 1) (W s) (δ r (s+0) + δ r (s+ex))
    rw [add_zero]; exact sa_y_W r s
  · exact tz_W r s
  · exact ax_W r s
  · exact sb_y_W r s
  exact sb_z_W r s

theorem pull_flux (hr : ∀ s, Commute R (W s)) (i : Site L) (a : Axis) (s : Cell L) :
    Commute (pull R i a) (W s) := by
  have hc := spin_face i a s
  simpa only [pull,bit_pair,cross_zero] using (hc.mul_left_comm (hr s)).mul_left hc

theorem pull_flat (hr : ∀ s, Commute R (W s)) (i : Site L) (a : Axis) :
    Commute (pull R i a) (flat L) := vacuum_commute (fun s _ => pull_flux hr i a s)

theorem pull_dress (R : Obs L) (i : Site L) (a : Axis) : pull R i a = dress (σ i a) R := by
  rw [pull,dress,star_eq_conjTranspose,(σ_hermitian i a).eq]

theorem pull_norm (R : Obs L) (i : Site L) (a : Axis) : ‖pull R i a‖ = ‖R‖ := by
  rw [pull_dress,norm_dress (σ_unitary _ _)]

theorem pull_nonneg (h : 0 ≤ R) (i : Site L) (a : Axis) : 0 ≤ pull R i a := by
  simpa only [mul_zero,zero_mul,pull] using compress_mono h (σ_hermitian i a)

theorem pull_inv (hl : Even L) (hi : A * R = 1-flat L) (i : Site L) (a : Axis) :
    pull A i a * pull R i a * flat L = flat L := by
  rw [pull_dress,pull_dress,← dress_mul (σ_unitary _ _),hi,dress_sub,dress_one (σ_unitary _ _),
    ← pull_dress,sub_mul,one_mul,pull,mul_assoc (σ i a * _),mul_assoc,← mul_assoc (flat L),
    field_zero hl,mul_zero,sub_zero]

theorem pull_lower (hl : Even L) {b : ℝ} (ha : b • (1-flat L) ≤ A * (1-flat L))
    (i : Site L) (a : Axis) :
    b • flat L ≤ flat L * pull A i a * flat L := by
  have hv := compress_mono (compress_mono ha (σ_hermitian i a))
    (isHermitian_iff_isSelfAdjoint.mpr (flat_proj L).isSelfAdjoint)
  have he : (1-flat L) * σ i a * flat L = σ i a * flat L := by
    rw [sub_mul,one_mul,sub_mul,field_zero hl,sub_zero]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_assoc] at hv
  rw [mul_assoc] at he
  rw [he,← mul_assoc (σ i a),σ_sq,one_mul,(flat_proj L).isIdempotentElem.eq] at hv
  simpa only [pull,mul_assoc] using hv

theorem pull_properties (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L)
    (i : Site L) (a : Axis) :
    let T := pull (offsetH L x y κ e) i a
    let G := pull (ray L x y κ e) i a
    Commute G (flat L) ∧ Commute T (flat L) ∧
    T * G * flat L = flat L ∧ G * T * flat L = flat L ∧
    (2*barrier) • flat L ≤ flat L * T * flat L ∧ 0 ≤ G ∧ ‖G‖ ≤ 400000 := by
  exact ⟨pull_flat (ray_flux hL hl hx hy hm he) _ _,
    pull_flat (fun s => (base_W _ _ s).sub_left ((Commute.one_left _).smul_left _)) _ _,
    pull_inv hl (ray_left hL hl hx hy hm he) _ _,pull_inv hl (ray_right hL hl hx hy hm he) _ _,
    pull_lower hl (off_flat hL hl hx hy hm he) _ _,pull_nonneg (ray_nonneg hL hl hx hy hm he) _ _,
    (pull_norm _ _ _).le.trans (ray_norm hL hl hx hy hm he)⟩

end Coupled
end Kitaev
