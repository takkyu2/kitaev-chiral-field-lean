module

public import Chiral.LowRows
public import Chiral.LocalGauge
public import Chiral.Cropped
public import Chiral.SpinChannel

/-!
# Exact exterior transport of high-mode nullspaces and localized comparison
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

theorem empty_away (h : Away p r T) (he : EmptyRows leg B Y) :
    EmptyRows leg (dress h.gauge B) (dress T Y) := by
  apply empty_square
  rw [Matter.dress_star,← dress_mul h.gauge_unit,← h.form_action,← dress_mul h.unit]
  have hc : form leg (star B * B) * Y = 0 := by
    rw [form_sq,Matrix.smul_mul,Finset.sum_mul]
    simp only [mul_assoc,show ∀ i, row leg B i * Y = 0 from he,mul_zero,Finset.sum_const_zero,smul_zero]
  rw [hc]; simp [dress]

theorem near_faint (hb : EmptyRows leg E Y) (hy : ‖Y‖ ≤ 1) (he : ‖pad p r * (B-E)‖ ≤ a) :
    Faint leg B p r Y (2*a) := by
  intro i hi
  have hv := row_norm (legs L) (pad p r * (B-E)) i
  rw [row_local _ _ ((mem_pins _).mp hi),row_difference] at hv
  have hu := contract_right hy (row leg B i - row leg E i)
  rw [sub_mul,hb i,sub_zero] at hu
  exact hu.trans (hv.trans (mul_le_mul_of_nonneg_left he (by norm_num)))

theorem travel_faint (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (ht : 0 < t) (h : Away p s T) (hg : h.change g = k)
    (hY : ‖Y‖ ≤ 1) (he : EmptyRows leg (Shell.high g x y κ t) Y)
    (hn : MaskCost n c) (hm : 0 < m) (hj : n ≤ m) (hr : r+2*m+1 ≤ s) :
    Faint leg (Shell.high k x y κ t) p r (dress T Y) (2*(2*spent c t n m)) := by
  have hu := h.matrix_fit (s := r+2*m) hr g x y κ
  rw [hg] at hu
  have hh := window_compare (s := r) (chart (matrix_star _ _ _ _))
    ((chart (matrix_star g x y κ)).turn h.gauge_unit) (matrix_bounded hx hy hk _)
    (by rw [norm_dress h.gauge_unit]; exact matrix_bounded hx hy hk _) hu le_rfl
    (by have := hn.pos; unfold spent; positivity : 0 ≤ spent c t n m)
    (hn.wider hm hj ht (by linarith : t ≤ 2*t))
  rw [Chart.turn_eval] at hh
  exact near_faint (empty_away h he) ((norm_dress h.unit _).le.trans hY) hh

theorem core_weak (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hb : star B = B) (hv : ‖Bᵀ‖ ≤ 1) (hP : EmptyRows leg B P)
    (hY : ‖Y‖ ≤ 1) (hz : sector k * Y = Y) (hf : Faint leg B p r Y a) (X : Obs L) :
    ‖star Y * (process k p P (hardCore B p r) X - X) * Y‖ ≤
      2*(Real.pi/2 * ((pins p r).card*a))*‖X‖ := by
  have he := hard_star hb (pad_proj p r).isSelfAdjoint.star_eq
  have hs := hard_symm B (pad_symm p r)
  apply spin_bound hL hl hp hn he hs hY hz
  exact (flow_small_star (mix_star (copies (legs L)) he hs)
    (by positivity : 0 ≤ Real.pi/2) _).trans (mul_le_mul_of_nonneg_left
      (hard_vacuum (copies (legs L)) hv (copy_faint hp.proj hn hf) (copy_empty hP Y))
        (by positivity))

theorem core_to_full (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hX : Local (p,false) s X) (hs : s < L/2)
    (h : PolarTravel p r w a B) (hr : s+m*(4*w) ≤ r) (hm : 60 ≤ m) (hj : n ≤ m)
    (hP : EmptyRows leg B P) (hY : ‖Y‖ ≤ 1) (hz : sector k * Y = Y)
    (hf : Faint leg B p r Y b) :
    ‖star Y * (process k p P (hard B 1) X - X) * Y‖ ≤
      (cropCost p s m n a + 2*(Real.pi/2 * ((pins p r).card*b)))*‖X‖ := by
  have he := core_weak hL hl hp hn h.herm h.neg.src hP hY hz hf X
  have hh := core_shift hL hl hp hn hX hs h hr hm hj
  rw [norm_sub_rev] at hh
  rw [add_mul,← sub_add_sub_cancel (process k p P (hard B 1) X) (process k p P (hardCore B p r) X) X,
    mul_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((contract_right hY _).trans
    ((contract_left ((norm_star Y).le.trans hY) _).trans hh)) he)

end Soft
end Kitaev
