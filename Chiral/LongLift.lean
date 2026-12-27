module

public import Chiral.SoftLift
public import Chiral.LossScale

/-!
# Removing a short part and putting the tail back exactly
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

open Scale Propagation
variable {D N : ℕ} {v : ℝ}

abbrev clip (p : Cell L) (s : ℕ) (X : Obs L) := Propagation.cut (p,false) s X

theorem long_lift (h : SpinWindow L x y κ t u) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (d : Chart (exactH L x y κ)) (hX : Envelope p (l+D) X a v) (hh : star X = X)
    (ht : t ≤ 1) (hv : 0 < v) (hr : 2*core N t < L/2)
    (hs : s ≤ outer N t) (hz : N*v ≤ (s:ℝ)) (hc : Precise D l N t)
    (ha : ‖centered k p P (hardAt k x y κ t) (clip p s X)‖ ≤ b)
    (hb : a/(N:ℝ)^D ≤ b) :
    Lifts (under d u) p X l ((sumCost l+2)*b) (64*((N:ℝ)^2/t)) := by
  have hm := h.positive
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hc.1
  have hs' : (s:ℝ) ≤ 64*((N:ℝ)^2/t) := by
    apply (Nat.cast_le.mpr hs).trans
    apply (outer_le hc.1 hm ht).2.2.trans
    gcongr
    · norm_num
    exact le_self_pow₀ hN (by decide)
  have hv' := ((le_mul_of_one_le_left hv.le hN).trans hz).trans hs'
  have he := cut_spec (p,false) s X
  have hY := short_lift h hp hn d he.1 (cut_herm hh p s) ht hr hs hc ha
    ((div_le_div_of_nonneg_right (he.2.2.1.trans hX.norm) (by positivity)).trans hb)
  have hZ := shed hX hv hN (le_trans hz (le_add_of_nonneg_right zero_le_one)) hs' hv'
  have hh' : star (loss (p,false) s X) = loss (p,false) s X := by
    change star (X-clip p s X) = X-clip p s X
    rw [star_sub,hh,clip,cut_herm hh]
  have hu := hY.add (Lifts.same _ hZ hh')
  have hh' : clip p s X + loss (p,false) s X = X := by
    change clip p s X + (X - clip p s X) = X
    abel
  rw [clip] at hh'
  rw [hh'] at hu
  exact hu.mono (by positivity) (by linarith) le_rfl

end Soft
end Kitaev
