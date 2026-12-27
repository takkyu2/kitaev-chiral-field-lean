module

public import Chiral.TriadGrid

/-!
# Six distinct Fourier modes of the three cyclic pairs
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Grid Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {t : Bool → ℂ}

def ray (L : ℕ) (a : Axis) : Cell L := offset L (a+1) - offset L a
def atZero (t : Bool → ℂ) : Axis → ℂ := ![t false,t true,1]
def coeff (t : Bool → ℂ) (a : Axis) := atZero t (a+1) * star (atZero t a)
def dirs (L : ℕ) (i : Axis × Bool) := if i.2 then -ray L i.1 else ray L i.1
def both (t : Bool → ℂ) (i : Axis × Bool) :=
  if i.2 then -star (coeff t i.1) else coeff t i.1

def amp (t : Bool → ℂ) (k : Cell L) (a : Axis) :=
  atZero t a * wave (offset L a) k
def cycle (t : Bool → ℂ) (k : Cell L) :=
  ∑ a : Axis, amp t k (a+1) * star (amp t k a)

omit [NeZero L] in
theorem ray_ne (hL : 3 ≤ L) (a : Axis) : ray L a ≠ 0 := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  fin_cases a <;> simp [ray,offset]

omit [NeZero L] in
theorem dirs_inj (hL : 3 ≤ L) : Function.Injective (dirs L) := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  have h : (1 : ZMod L) ≠ -1 := by
    have hv : (↑(2:ℕ) : ZMod L).val = 2 := ZMod.val_natCast_of_lt hL
    intro he
    have hh : (2 : ZMod L) = 0 := by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp he
    rw [Nat.cast_ofNat,hh,ZMod.val_zero] at hv
    contradiction
  rintro ⟨a,b⟩ ⟨d,e⟩
  fin_cases a <;> fin_cases d <;> cases b <;> cases e <;>
    simp [dirs,ray,offset,Prod.ext_iff,h,Ne.symm h]

theorem unit_both (ht : ∀ b, ‖t b‖ = 1) (i : Axis × Bool) : ‖both t i‖ = 1 := by
  have hc (a : Axis) : ‖atZero t a‖ = 1 := by fin_cases a <;> simp [atZero,ht]
  unfold both
  split <;> simp [coeff,hc]

theorem cycle_eq (t : Bool → ℂ) (k : Cell L) : cycle t k = trig (ray L) (coeff t) k := by
  apply Finset.sum_congr rfl
  intro a _
  rw [amp,amp,ray,sub_eq_add_neg,wave_add,← wave_star,coeff,star_mul]
  ring

theorem modes_eq (t : Bool → ℂ) (k : Cell L) :
    trig (dirs L) (both t) k = cycle t k - star (cycle t k) := by
  rw [cycle_eq,trig,trig,Fintype.sum_prod_type,star_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [dirs,both,ite_true,Bool.false_eq_true,ite_false,star_mul,wave_star]
  ring

theorem cycle_im (t : Bool → ℂ) (k : Cell L) :
    (cycle t k).im = S (t false * root k.1) (t true * root k.2) := by
  simp [cycle,Fin.sum_univ_three,amp,atZero,wave,offset,S]
  ring

theorem cycle_total (hL : 3 ≤ L) (t : Bool → ℂ) :
    ∑ k : Cell L, (cycle t k).im = 0 := by
  rw [← Complex.im_sum]
  simp only [cycle_eq,trig_zero (ray_ne hL),Complex.zero_im]

theorem cycle_square (hL : 3 ≤ L) (ht : ∀ b, ‖t b‖ = 1) :
    ∑ k : Cell L, (cycle t k).im ^ 2 = 3 / 2 * (L:ℝ)^2 := by
  have he (z : ℂ) : ‖z - star z‖^2 = 4 * z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp
    ring
  have hh := trig_norm (dirs_inj hL) (unit_both ht)
  simp only [modes_eq,he,← Finset.mul_sum,Fintype.card_prod,Fintype.card_bool,
    Axis,Fintype.card_fin] at hh
  push_cast at hh
  linarith only [hh]

end Triad
end Kitaev
