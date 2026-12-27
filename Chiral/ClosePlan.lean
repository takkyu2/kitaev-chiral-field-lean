module

public import Chiral.FinalBill
public import Chiral.FinalClear
public import Chiral.EnterPlan

/-!
# Closing the terminal interpolation for a finite sequence of exact eliminations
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


namespace Plan
variable (P)

theorem final_accepts :
    ∀ᶠ N : ℕ in atTop, ∀ x y κ, NearModel x y κ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
        AdmitsLoss (exactH L x y κ) (P.lossBase N) (P.g N) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (low_relative P.D)
  filter_upwards [large_base,eventually_ge_atTop b] with N h hN
  intro x y κ hm
  have ht := P.energy_range h le_rfl
  have hu : N ≤ P.lossBase N := le_self_pow₀ h.nat (by unfold ballast; omega)
  exact hb _ (hN.trans hu) _ ht.1 ht.2.1
    (ht.2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hu) _) ht.1.le))
    x y κ hm.hx hm.hy hm.mass hm.small

theorem compare_last (h : Base N) (hn : 32*((P.last:ℝ)+2) ≤ N)
    (hc : ∀ j ≤ P.orderOut, allowances j P.m N)
    (hb : LocalControl (exactH L x y κ) F (P.g N) (P.size N) (P.b N) (P.c N) (meshTol L) (P.v N))
    (ha : A.IsHermitian) (hi : Through P N P.last P.orderOut x y κ A) :
    |spacing A-spacing (exactH L x y κ)| ≤
      2*(P.price N P.last+P.b N)*extent (exactH L x y κ)+4*P.c N := by
  obtain ⟨d,V,_,D,X,Y,hr⟩ := hi
  obtain ⟨h₁,h₂,h₃⟩ := P.final_fees h hn
  have hs := segment_ready hr.keep.model hr.herm hr.cone hr.total (P.pace_step h le_rfl hc)
    (P.time_enough h _) (P.positive_radius h _) (P.previous h _) (P.final_speed h)
    (by unfold lastOrder FinalStep.order orderOut; omega) (P.final_pace h hc)
    (P.final_block h) (P.final_weak h) (P.final_tail h hc) hb h₁ (P.bpos h).le (P.cpos h) h₂ h₃
  have he : 4*P.g N ≤ 2*P.energy N P.last := by
    unfold g; linarith only [P.separate h P.last,P.energy_pos h (P.last+1)]
  have hu := (hs.finish hr.keep he).2
  obtain ⟨r,hr'⟩ := related_levels hr.rel ha (hr.keep.model.add (sum_herm hr.herm))
  have hd := hb.clear.dim
  unfold spacing
  rw [hr' 3 hd,hr' 2 (by omega),add_sub_add_right_eq_sub]
  exact hu

end Plan

end Schedule
end Kitaev
