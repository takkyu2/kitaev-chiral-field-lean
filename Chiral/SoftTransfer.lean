module

public import Chiral.PhysicalCopy
public import Chiral.SliceHigh

/-!
# Transfer of an undetected norm column in an arbitrary flux background to the soft modes of one flat sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch
open scoped MatrixOrder

set_option synthInstance.maxSize 1024

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w : ℕ} {x y κ t C a b : ℝ} {X Y P Z : Obs L}
variable {B F D : Op (Pin L)}

def narrow (k : Gauge L) (x y κ u : ℝ) (p : Cell L) (l : ℕ) (Y P : Obs L) :=
  output Y P (high k x y κ u) (high k x y κ (2*u)) p l

def moveCost (p : Cell L) (u C : ℝ) (d m n l s j : ℕ) :=
  let a := spent C u n d
  transferCost L p l s m n a (12*3^j*a)

theorem MaskCost.transfer (h : MaskCost n C) (hL : 2 ≤ L)
    (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    {d : ℕ} (hd : 0 < d) (hnd : n ≤ d) (ht : 0 < t) (hr : 4*d ≤ radius r j)
    (hl : l+2*d ≤ radius r j) (hs : s + 8*m*(2*d) ≤ l) (hts : s < L/2)
    (hm : 60 ≤ m) (hn : n ≤ m)
    (hu : D ∈ unitary (Op (Pin L))) (hc : Commute D (pad p l))
    {R : ℕ} (hR : radius r j ≤ R)
    (ha : Agree p R 2 (matrix k x y κ) (dress D (matrix g x y κ)))
    (he : Embedded k (dress D (chosen (modeFilter g x y κ t) (radius r) p j)) Y)
    (hp : Slice k x y κ P) (hP : P ≠ 0)
    (ho : Local (p,false) s X) (hh : star X = X) :
    ‖X*Y‖^2 ≤ ‖observe k p (X*X) * narrow k x y κ (threshold t j) p l Y P‖ +
      moveCost p (threshold t j) C d m n l s j * ‖X‖^2 := by
  have hv := threshold_pos ht j
  have hb := h.mask_travel hL hx hy hk hd hnd hv
    (by linarith : threshold t j ≤ 2*threshold t j) p l k
  have hf := h.mask_travel hL hx hy hk hd hnd hv
    (by linarith : threshold t j ≤ 2*(2*threshold t j)) p l k
  have hh' := soft_fix (chart (matrix_star k x y κ)) (matrix_skew _ _ _ _)
    (by positivity : 0 < 2*threshold t j)
  have hc' := h.pos
  apply move_column hL hts ho hh hp.proj hP he.proj he.inside hb hf hh' hs hm hn
    (by unfold spent; positivity) _ (slice_high hL hp hv)
  intro i hi
  exact h.undetected hL hx hy hk hd hnd ht hr hl hu hc hR ha he ((mem_pins _).mp hi)

end Shell
end Kitaev
