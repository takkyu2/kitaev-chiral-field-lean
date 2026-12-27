module

public import Chiral.NarrowControl
public import Chiral.ShellRelative
public import Chiral.LocalSum

/-!
# A quantitative undetected-column bound using only physical low-energy cancellation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w d : ℕ} {x y κ t C a b u e z : ℝ} {X Y P Z V : Obs L}
variable {B F D : Op (Pin L)}

def tiny (j : ℕ) := 1/(64*((4096:ℝ)^j)^2)

theorem tiny_pos (j : ℕ) : 0 < tiny j := by unfold tiny; positivity

theorem sum_loss (ha : 0 ≤ a) {j : ℕ} :
    tiny j*a ≤ decay a j/2 := by
  have he : (1:ℝ) ≤ 4096^j := one_le_pow₀ (by norm_num)
  unfold tiny decay
  field_simp
  nlinarith only [ha,mul_le_mul_of_nonneg_left he ha]

theorem column_loss {v c f q m : ℝ} (_ht : 0 ≤ f) (hx : c ≤ a) (hv : v ≤ a)
    (hw : 0 ≤ c) (hz : 0 ≤ z) (hm : 0 ≤ m)
    (hd : b ≤ z*a) (hj : m ≤ z) (hq : q ≤ z)
    (he : f^2 ≤ c * (2*b + v*m) + z*c^2 + q*c^2) (hj' : z = tiny j) :
    f ≤ decay a j/2 := by
  subst z
  have ha := hw.trans hx
  have hu := (tiny_pos j).le
  have hh : c * (2*b + v*m) ≤ a * (2*(tiny j*a)+a*tiny j) := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul hv hj hm ha)) hw)
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hc := pow_le_pow_left₀ hw hx 2
  have hh' := add_le_add (add_le_add hh (mul_le_mul_of_nonneg_left hc hu))
    (mul_le_mul hq hc (sq_nonneg _) hu)
  apply le_of_sq_le_sq _ (by unfold decay; positivity)
  apply (he.trans hh').trans
  unfold tiny decay
  field_simp
  nlinarith [sq_nonneg a]

theorem MaskCost.small_column (h : MaskCost n C) (h₂ : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hb : |κ| ≤ 1)
    (ht : 0 < t) (hv : threshold t j ≤ 1) (hL : 8 ≤ L*bulkGap x y κ)
    (hd : 0 < d) (hnd : n ≤ d) (hr : 4*d ≤ radius r j) (hl' : l+2*d ≤ radius r j)
    (hs : s+8*m*(2*d) ≤ l) (hts : s < L/2) (hm : 60 ≤ m) (hn : n ≤ m)
    (hu : D ∈ unitary (Op (Pin L))) (hc : Commute D (pad p l))
    {R : ℕ} (hR : radius r j ≤ R)
    (ha : Agree p R 2 (matrix k x y κ) (dress D (matrix g x y κ)))
    (hy' : Embedded k (dress D (chosen (modeFilter g x y κ t) (radius r) p j)) Y)
    (hp : Slice k x y κ P) (hP : P ≠ 0)
    (ho : Local (p,false) s X) (hh : star X = X)
    (hV : Cancels k x y κ e V) (he : 0 < e)
    (hX : ‖X‖ ≤ a) (hw : ‖V‖ ≤ a) (ha' : ‖X-V‖ ≤ tiny j*a)
    (hi : bulkGap x y κ < 8*threshold t j → interference L s ≤ tiny j)
    (hM : momentError n (bandwidth l (threshold t j)) e ≤ tiny j)
    (hD : moveCost p (threshold t j) C d m n l s j ≤ tiny j) :
    ‖X*Y‖ ≤ decay a j/2 := by
  have ht' := threshold_pos ht j
  have hh' := h.transfer h₂ hx hy hb hd hnd ht hr hl' hs hts hm hn hu hc hR ha hy' hp hP ho hh
  have hh'' := narrow_control h₂ hl hx hy hk ht' hv hL hp hP hy'.proj hy'.inside hts ho hV he
    (tiny_pos j).le hi l n
  exact column_loss (norm_nonneg _) hX hw (norm_nonneg _) (tiny_pos j).le
    (momentError_nn _ (bandwidth_pos _ ht').le he.le) ha' hM hD
    (hh'.trans (add_le_add hh'' le_rfl)) rfl

end Shell
end Kitaev
