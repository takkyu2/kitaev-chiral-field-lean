module

public import Chiral.PlanInput

/-!
# Ordered limits for matching and for relative bounds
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

open Filter
structure NearModel (x y κ : ℝ) : Prop where
  hx : Near x
  hy : Near y
  mass : κ ≠ 0
  small : |κ| ≤ Patch.maxMass 80

theorem large_nat (x : ℝ) : ∀ᶠ N : ℕ in atTop, x ≤ (N:ℝ) :=
  (eventually_ge_atTop ⌈x⌉₊).mono fun _N h => (Nat.le_ceil _).trans (Nat.cast_le.mpr h)

theorem large_base : ∀ᶠ N : ℕ in atTop, Base N :=
  (large_nat (10^40)).mono fun _N h => ⟨h⟩

namespace Plan
variable (P)

theorem open_window (hj : j ≤ P.last) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x y κ, NearModel x y κ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → OpenWindow P N j n L x y κ := by
  filter_upwards [large_base,large_nat (sumCost n+2),precise_eventually P.D P.D n] with N h hc hp
  intro x y κ hm
  have he := P.energy_range h (j := j+1) (by omega)
  have hv := spin_window_large hm.hx hm.hy hm.mass hm.small he.1 (P.energy_tiny h _)
  filter_upwards [hv,eventually_ge_atTop (4*core N (P.energy N (j+1))+2)] with L hs hL
  intro inst hl
  exact ⟨h,hj,hc,hs hl,by omega,hp _ he.1 he.2.1 he.2.2⟩

theorem accepts (hj : j ≤ P.last+1) :
    ∀ᶠ N : ℕ in atTop, ∀ x y κ, NearModel x y κ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
        AdmitsLoss (exactH L x y κ) (N^ballast j) (P.energy N j) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (low_relative P.D)
  filter_upwards [large_base,eventually_ge_atTop b] with N h hN
  intro x y κ hm
  have ht := P.energy_range h hj
  have hu : N ≤ N^ballast j := le_self_pow₀ h.nat (by unfold ballast; omega)
  have hv := hb _ (hN.trans hu) _ ht.1 ht.2.1
    (ht.2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hu) _) ht.1.le))
    x y κ hm.hx hm.hy hm.mass hm.small
  exact hv

end Plan

end Schedule
end Kitaev
