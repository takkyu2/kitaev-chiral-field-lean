module

public import Chiral.FinalSize

/-!
# Reference level spacing, width and local control on all sufficiently large even tori
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft Paths Majorana FluxBound Matter Bloch
open scoped MatrixOrder

variable {N n l j k : ℕ} {a b c x y κ : ℝ} {P : Plan}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H D : Obs L} {V X Y : Cell L → Obs L}
variable {d : Chart (exactH L x y κ)}

open Thermal FinalStep Filter
variable {g v u w : ℝ} {F : Frame (Space L)}

theorem NearModel.regime (h : NearModel x y κ) : explicitRegime (exchange x y) κ := by
  simpa [explicitRegime,exchange] using
    (show Near x ∧ Near y ∧ κ ≠ 0 ∧ |κ| ≤ Patch.maxMass 80 from ⟨h.hx,h.hy,h.mass,h.small⟩)

theorem norm_mass (x y κ : ℝ) : spinMass (exchange x y) κ = bulkGap x y κ := by
  simp [spinMass,exchange]

theorem NearModel.levels (h : NearModel x y κ) (hg : 0 < g) (hr : 16*g ≤ bulkGap x y κ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
      Clear (exactH L x y κ) g ∧ |spacing (exactH L x y κ)-bulkGap x y κ| ≤ g := by
  let K := exchange x y
  filter_upwards [eventually_ge_atTop (sizeCut K κ),large_nat (gapConstant K κ/g)] with L hL hu
  intro inst hl
  have hh : (exactH L x y κ).IsHermitian := spinH_hermitian (size_ge hL) _ _ _ _
  have hd := size_dim hL
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have ha : gapConstant K κ / L ≤ g := by
    rw [div_le_iff₀ hp,mul_comm]; exact (div_le_iff₀ hg).mp hu
  have hb : spinWidth K κ L ≤ g := by
    apply (width_rate h.regime L).trans
    apply le_trans _ ha
    apply div_le_div_of_nonneg_right _ hp.le
    apply mul_le_mul_of_nonneg_left _ h.regime.1.le
    linarith only [Real.pi_pos]
  obtain ⟨_,_,hw,_,hl'⟩ := physical_levels h.regime hl hL
  have hm : spinMass K κ = bulkGap x y κ := norm_mass x y κ
  have he := E_mono hh (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) (by omega : 3 ≤ Fintype.card (Space L))
  refine ⟨⟨hh,hd,hg,hw.trans hb,?_⟩,?_⟩
  · change 8*g ≤ E (spinH (exchange x y) 0 0 κ L) 4-E (spinH (exchange x y) 0 0 κ L) 1
    unfold exactH at he
    unfold K at hm
    linarith only [hl',hr,he,hm]
  rw [← hm]
  exact (physical_rate h.regime hl hL).trans ha

theorem NearModel.control (h : NearModel x y κ) (hg : 0 < g) (hr : 16*g ≤ bulkGap x y κ)
    (ha : 0 ≤ a) (hc : 0 < c) (hv : 1 ≤ v) (hN : v ≤ (N:ℝ)^8/g)
    (hb : lossFactor (4*a) g N ≤ b) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → AdmitsLoss (exactH L x y κ) N g →
      ∃ F, LocalControl (exactH L x y κ) F g a b c (meshTol L) v := by
  filter_upwards [eventually_ge_atTop (sizeCut (exchange x y) κ),mesh_budget ha hc hv,
    mesh_local h.regime,h.levels hg hr] with L hL hm hh ht
  intro inst hl hn
  have hs := (ht hl).1
  obtain ⟨F,hF⟩ := eigenbasis_exists hs.herm
  refine ⟨F,hs,hF,hv,mesh_pos L,hm.1,hm.2.1,⟨L/8,hm.2.2,?_⟩,N,hn,hN,hb⟩
  intro p X hX
  obtain ⟨z,hz⟩ := physical_local h.regime hl hL hF hX
  exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))⟩

end Schedule
end Kitaev
