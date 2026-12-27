module

public import Chiral.Transport
public import Chiral.Fourier
public import Chiral.NearRoot
public import Chiral.Energy

/-!
# Sitewise estimates for twisted and untwisted periodic link fields
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


open Grid
open scoped MatrixOrder

def bad (u v : Cell L → Bool) (r : Cell L) : ℝ :=
  if (u r ^^ v (r+ex)) = (v r ^^ u (r+ey)) then 0 else 1

def Clean (u v : Cell L → Bool) (r : Cell L) (m : ℕ) : Prop :=
  ∀ i j : ℕ, i < 2*m → j < 2*m → bad u v (place (base r m) i j) = 0

def twisted (z : ℂ) (u : Cell L → Bool) (r : Cell L) := z * sg (u r)

def siteValue (x y κ : ℝ) (z w : ℂ) (u v : Cell L → Bool) (c : Point L) :=
  atD (magnitude (generator x y κ (z • signedShift ex u) (w • signedShift ey v))) c

def blank (L : ℕ) : Cell L → Bool := fun _ => false

variable {x y κ : ℝ} {z w : ℂ} {k : ℕ} {u v : Cell L → Bool}

omit [NeZero L] in
theorem twisted_unit (hz : ‖z‖ = 1) (u : Cell L → Bool) :
    UnitField (twisted z u) := by
  intro r
  cases h : u r <;> simp [twisted,sg,h,hz]

omit [NeZero L] in
theorem twisted_ratio (z : ℂ) (u : Cell L → Bool) (r : Cell L) :
    ratioField (twisted 1 u) (twisted z u) r = z := by
  cases h : u r <;> simp [twisted,ratioField,sg,h]

omit [NeZero L] in
theorem twisted_trivial (hz : ‖z‖ = 1) (u : Cell L → Bool) (r : Cell L) :
    ratioField (twisted z u) (twisted z (blank L)) r = sg (u r) := by
  rw [ratioField,twisted,twisted,star_mul,sg_star,blank,sg,ite_eq_right (by decide),
    mul_one,mul_left_comm,scalar_phase _ hz,mul_one]

omit [NeZero L] in
theorem no_flux (L : ℕ) (r : Cell L) (m : ℕ) :
    Clean (blank L) (blank L) r m := by
  intro i j _ _
  simp [bad,blank]

omit [NeZero L] in
theorem Clean.flat {r : Cell L} {m : ℕ} (h : Clean u v r m) (hz : ‖z‖ = 1)
    (hw : ‖w‖ = 1) :
    Clear (ratioField (twisted z u) (twisted z (blank L)))
      (ratioField (twisted w v) (twisted w (blank L))) (base r m) (2*m) := by
  intro i j hi hj
  have hh := h i j hi hj
  simp only [bad,ite_eq_left_iff,one_ne_zero,imp_false,not_not] at hh
  rw [FlatAt,twisted_trivial hz,twisted_trivial hw,twisted_trivial hw,twisted_trivial hz,
    sg_mul,sg_mul,hh]

def radius (k : ℕ) := 2^(k+4)

theorem power_inside {m : ℕ} (hm : m < 2^(k+2)) : m * 4 ≤ radius k := by
  rw [radius,show k+4 = k+2+2 by omega,pow_add]
  exact Nat.mul_le_mul_right _ hm.le

theorem radius_le (k : ℕ) : 2^(k+1) ≤ radius k := by
  unfold radius
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem site_scaled (x y κ : ℝ) (z w : ℂ) (u v : Cell L → Bool) (c : Point L) :
    atD (CFC.sqrt (scaled x y κ (z • signedShift ex u) (w • signedShift ey v))) c =
      (16:ℝ)⁻¹ * siteValue x y κ z w u v c := by
  rw [scaled_root,siteValue,atD,atD,Matrix.smul_apply,Complex.real_smul,Complex.re_ofReal_mul]

theorem near_twist (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hL : 2*radius k < L)
    (u v : Cell L → Bool) (c : Point L) :
    |siteValue x y κ 1 1 u v c - siteValue x y κ z w u v c| ≤ 16/(2:ℝ)^k := by
  have hX := twist_polar_unit hz (shift_unit ex u)
  have hY := twist_polar_unit hw (shift_unit ey v)
  have hc : Clear (ratioField (twisted 1 u) (twisted z u))
      (ratioField (twisted 1 v) (twisted w v)) (base (cell c) (radius k)) (2*radius k) := by
    intro i j _ _
    simp [FlatAt,twisted_ratio,mul_comm]
  have he (m : ℕ) (hm : m < 2^(k+2)) :
      atD ((scaled x y κ ((1:ℂ) • signedShift ex u) ((1:ℂ) • signedShift ey v))^m) c =
      atD ((scaled x y κ (z • signedShift ex u) (w • signedShift ey v))^m) c := by
    have hh := transported_power hL (twisted_unit norm_one u) (twisted_unit norm_one v)
      (twisted_unit hz u) (twisted_unit hw v) x y κ c hc m (power_inside hm)
    unfold twisted at hh
    simp only [move_signed] at hh
    exact congrArg Complex.re hh
  have h := local_root_error (scaled_pos _ _ _ _ _) (scaled_pos _ _ _ _ _)
    (scaled_le hx hy hk hX hY) c he
  rw [site_scaled,site_scaled,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16⁻¹)] at h
  rw [div_eq_mul_inv] at h ⊢
  linarith

theorem far_twist (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hL : 2*radius k < L)
    (c : Point L) (hc : Clean u v (cell c) (radius k)) :
    |siteValue x y κ z w u v c - siteValue x y κ z w (blank L) (blank L) c| ≤
      16*diracCost/((2:ℝ)^k)^3 := by
  have he (m : ℕ) (hm : m < 2^(k+2)) :
      atD ((scaled x y κ (z • signedShift ex u) (w • signedShift ey v))^m) c =
      atD ((refMat L x y κ z w)^m) c := by
    have hh := transported_power hL (twisted_unit hz u) (twisted_unit hw v)
      (twisted_unit hz (blank L)) (twisted_unit hw (blank L))
      x y κ c (hc.flat hz hw) m (power_inside hm)
    unfold twisted at hh
    simp only [move_signed] at hh
    exact congrArg Complex.re hh
  have hr := local_comparison (scaled_pos _ _ _ _ _) c hx hy hk hz hw
    ((radius_le k).trans (by omega : radius k ≤ L)) c he
  rw [← ref_at x y κ z w c, refMat,Matter.translate,Matter.translate,site_scaled,site_scaled,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16⁻¹)] at hr
  unfold blank
  rw [div_eq_mul_inv] at hr ⊢
  linarith

end Patch
end Kitaev
