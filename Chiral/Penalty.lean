module

public import Chiral.FullFrequency

/-!
# A uniform lower bound per frustrated face at arbitrary exchange ratios
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FluxBound
open scoped MatrixOrder
open Real Set MeasureTheory Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {X Y : Op ι} {B x y : ℝ}

theorem window_bound (hB : 1 ≤ B) (hx : x^2 ≤ B^2) (hy : y^2 ≤ B^2)
    {t : ℝ} (ht : t ∈ Ioc (2*B) (3*B)) :
    4/(12^4 * B^6) ≤ t^2 / (1 + y^2 + t^2 + x^2)^4 := by
  have hb : 0 < B := by linarith
  have hh : (2*B)^2 ≤ t^2 := pow_le_pow_left₀ (by positivity) ht.1.le _
  have ht' : t^2 ≤ (3*B)^2 :=
    pow_le_pow_left₀ (by linarith [ht.1]) ht.2 _
  have hs : 1+y^2+t^2+x^2 ≤ 12*B^2 := by nlinarith
  calc
    _ = (2*B)^2 / (12*B^2)^4 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem window_penalty (hB : 1 ≤ B) (hx : x^2 ≤ B^2) (hy : 0 ≤ y) (hy' : y^2 ≤ B^2)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) {t : ℝ}
    (ht : t ∈ Ioc (2*B) (3*B)) :
    (3/5*(1/3)*x^2*y^2*comm2 X Y) * (4/(12^4 * B^6)) ≤ difference X Y x y t := by
  have hb : 0 < B := by linarith
  have ht' : 0 < t := by linarith [ht.1]
  have hc : 0 ≤ comm2 X Y := hs_nonneg _
  have hh : (2*B)^2 ≤ t^2 := pow_le_pow_left₀ (by positivity) ht.1.le _
  have he := log_penalty (pow_pos ht' 2) (show 4*x^2 ≤ t^2 by nlinarith) hy hX hY
  rw [difference_eq _ _ _ _ ht']
  exact le_trans (mul_le_mul_of_nonneg_left (window_bound hB hx hy' ht) (by positivity))
    (le_sub_iff_add_le'.mpr he)

theorem uniform_loss [Nonempty ι] (hB : 1 ≤ B) (hx : x^2 ≤ B^2) (hy : y^2 ≤ B^2)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    x^2*y^2*comm2 X Y / (25920 * π * B^5) ≤
      twistEnergy (1 : Op ι) 1 x y - twistEnergy X Y x y := by
  have hb : 0 < B := by linarith
  rw [← energy_abs (1 : Op ι) 1 x y,← energy_abs X Y x y]
  have hd := difference_int X Y |x| |y|
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] difference X Y |x| |y| := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht'
    rw [Pi.zero_apply,difference_eq _ _ _ _ ht',sub_nonneg]
    exact log_global (pow_pos ht' 2) _ (abs_nonneg _) hX hY
  have hs : Ioc (2*B) (3*B) ⊆ Ioi 0 := fun _ ht' => (by positivity : 0 < 2*B).trans ht'.1
  have hm := setIntegral_mono_set hd.1 hn (Eventually.of_forall (show ∀ t, t ∈ Ioc (2*B) (3*B) →
    t ∈ Ioi 0 from fun _ h => hs h))
  rw [hd.2] at hm
  let C := 3/5*(1/3)*x^2*y^2*comm2 X Y * (4/(12^4 * B^6))
  have hl : ∀ t ∈ Ioc (2*B) (3*B), C ≤ difference X Y |x| |y| t := by
    intro t ht
    simpa [C] using window_penalty hB (show |x|^2 ≤ B^2 by simpa)
      (abs_nonneg y) (show |y|^2 ≤ B^2 by simpa) hX hY ht
  have ha := setIntegral_mono_on (integrableOn_const (C := C) (by simp [volume_Ioc]))
    (hd.1.mono_set hs) measurableSet_Ioc hl
  rw [setIntegral_const,volume_real_Ioc,show max (3*B-2*B) 0 = B by
    rw [max_eq_left (by linarith)]; ring,smul_eq_mul] at ha
  apply le_of_mul_le_mul_left _ pi_pos
  refine le_trans (le_of_eq ?_) (ha.trans hm)
  unfold C
  field_simp
  ring

variable {L : ℕ} [NeZero L]

/-- Cost in the negative singular-value sum of the periodic extension (before parity). -/
theorem periodic_flux (hB : 1 ≤ B) (hx : x^2 ≤ B^2) (hy : y^2 ≤ B^2)
    (u v : Cell L → Bool) :
    x^2*y^2*(negativeFaces u v : ℝ) / (6480 * π * B^5) ≤
      twistEnergy (1 : Op (Cell L)) 1 x y -
        twistEnergy (signedShift ex u) (signedShift ey v) x y := by
  have h := uniform_loss hB hx hy (shift_unit ex u) (shift_unit ey v)
  rw [shift_comm] at h
  exact le_trans (le_of_eq (by ring)) h

end FluxBound
end Kitaev
