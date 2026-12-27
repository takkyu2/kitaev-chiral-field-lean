module

public import Chiral.SmallColumn
public import Chiral.CutoffMap

/-!
# Column bound on the total undetected space without a sector or volume factor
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

variable {Q : Gauge L → Cell L → ℕ → Obs L}

theorem test_sum_proj {T : Gauge L → Obs L} {A : Gauge L → Op (Pin L)}
    (h : ∀ g, SliceTest g p s (A g) (T g)) : IsStarProjection (∑ g, T g) := by
  constructor
  · change (∑ g, T g)*(∑ g, T g) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum,Finset.sum_eq_single g]
    · exact (h g).proj.isIdempotentElem.eq
    · exact fun k _ hne => (h g).other (h k) hne.symm
    simp
  change star (∑ g, T g) = _
  rw [star_sum]
  exact Finset.sum_congr rfl (fun g _ => (h g).proj.isSelfAdjoint)

theorem MaskCost.family_column (h : MaskCost n C) (h₂ : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hb : |κ| ≤ 1)
    (ht : 0 < t) (hv : threshold t j ≤ 1) (hL : 8 ≤ L*bulkGap x y κ)
    (hd : 0 < d) (hnd : n ≤ d) (hr : 4*d ≤ radius r j) (hl' : l+2*d ≤ radius r j)
    (hs : s+8*m*(2*d) ≤ l) (hts : 32*radius r j ≤ L) (hm : 60 ≤ m) (hn : n ≤ m)
    (hp : Slice k x y κ P) (hP : P ≠ 0) (hh : star V = V)
    (hV : Cancels k x y κ e V) (he : 0 < e)
    (hw : ‖V‖ ≤ a) (ho : ‖Propagation.loss (p,false) s V‖ ≤ tiny j*a)
    (hi : bulkGap x y κ < 8*threshold t j → interference L s ≤ tiny j)
    (hM : momentError n (bandwidth l (threshold t j)) e ≤ tiny j)
    (hD : moveCost p (threshold t j) C d m n l s j ≤ tiny j)
    (hq : Family (masks L x y κ t) (radius r) (buffer r) Q) :
    ‖V * ∑ g, Q g p j‖ ≤ decay a j := by
  let X := Propagation.cut (p,false) s V
  have ha := (norm_nonneg _).trans hw
  have hx' : ‖V-X‖ ≤ tiny j*a := ho
  obtain ⟨h₁,_,h₂',h₃⟩ := Propagation.cut_spec (p,false) s V
  rw [hh] at h₃
  have hb' : buffer r j < L/2 := by unfold buffer; omega
  have hf := fun g => hq.slice g p j
  have hh' : ‖X * ∑ g, Q g p j‖ ≤ decay a j/2 := by
    apply flat_columns h₂ hl (by unfold buffer; omega) hb' hf h₁ h₃.symm
      (by unfold decay; positivity) (hp.live hP) x y κ
    intro g D hu hc hz Y hy'
    exact h.small_column h₂ hl hx hy hk hb ht hv hL hd hnd hr hl' hs (by omega) hm hn hu (hc l)
      (by unfold buffer; omega) hz hy' hp hP h₁ h₃.symm hV he (h₂'.trans hw) hw
      (by rw [norm_sub_rev]; exact hx') hi hM hD
  have hv' := (contract_right (proj_norm (test_sum_proj hf)) (V-X)).trans
    (hx'.trans (sum_loss ha))
  rw [sub_mul] at hv'
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hv' hh').trans_eq (by ring))

end Shell
end Kitaev
