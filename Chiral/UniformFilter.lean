module

public import Chiral.SingleProduct
public import Chiral.FarDrift
public import Chiral.Polar

/-!
# A common propagation speed and local filter estimates on the whole coupling patch
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

def patchV := Propagation.cost 1 4 (Real.exp 2)

theorem bare_strength (hx : Near x) (hy : Near y) :
    Propagation.strength (exchange x y) 0 0 0 ≤ 4 := by
  have h : 0 ≤ x := by linarith [hx.1]
  have k : 0 ≤ y := by linarith [hy.1]
  simp [Propagation.strength,exchange,Fin.sum_univ_three,Axis,abs_of_nonneg h,abs_of_nonneg k]
  linarith [hx.2,hy.2]

theorem bare_layer (hx : Near x) (hy : Near y) (L : ℕ) [NeZero L] :
    Layer (exactH L x y 0) 1 4 := by
  obtain ⟨T,he,ht⟩ := spin_layer L (exchange x y) 0 0 0
  exact ⟨T,he,fun p => (ht p).mono (bare_strength hx hy)⟩

theorem bare_speed (hx : Near x) (hy : Near y) (L : ℕ) [NeZero L] :
    Speed (exactH L x y 0) 1 patchV := by
  simpa only [patchV,Nat.cast_one,mul_one,one_mul] using
    (bare_layer hx hy L).speed (μ := 1) zero_le_one

theorem patchV_nn : 0 ≤ patchV := (bare_speed near_one near_one 2).nonneg

def unfiltered (r n : ℕ) (d : ℝ) := 2*d*((r:ℝ)+1)^n
def slowBill (w : ℝ) (r n : ℕ) (d : ℝ) := filterCost patchV w r 0 n*d
def tiltBill (w : ℝ) (r n : ℕ) (d : ℝ) := filterCost patchV w r 1 n*d

theorem slow_env (hx : Near x) (hy : Near y) (hw : 0 < w) (h : Piece i r X d) (n : ℕ) :
    Envelope i.1 n (slow x y w X) (slowBill w r n d) 1 :=
  profile_one (h.channel (static_all _ _ _) (bare_speed hx hy L) (chosen_diag _ _ _) hw) n

theorem tilt_env (hx : Near x) (hy : Near y) (hw : 0 < w) (h : Piece i r X d) (n : ℕ) :
    Envelope i.1 n (tilt x y w X) (tiltBill w r n d) 1 :=
  profile_one (h.generator (static_all _ _ _) (bare_speed hx hy L) (chosen_diag _ _ _) hw) n

def biBill (w : ℝ) (r n : ℕ) (d : ℝ) :=
  |(1/2:ℝ)| * (8*(unfiltered r n d+slowBill w r n d)*tiltBill w r n d)

def triBill (w : ℝ) (r n : ℕ) (d : ℝ) :=
  |(1/6:ℝ)| * (8*(8*(unfiltered r n d+unfiltered r n d+slowBill w r n d)*
    tiltBill w r n d)*tiltBill w r n d)

theorem bicom_env (hx : Near x) (hy : Near y) (hw : 0 < w) (ha : Piece i r X d)
    (hb : Piece i r Y d) (n : ℕ) :
    Envelope i.1 n (bicom x y w X Y) (biBill w r n d) 1 :=
  (((fixed_piece ha n).add (slow_env hx hy hw ha n)).comm
    (tilt_env hx hy hw hb n) zero_le_one).real _

theorem tricom_env (hx : Near x) (hy : Near y) (hw : 0 < w) (ha : Piece i r X d)
    (hb : Piece i r Y d) (hc : Piece i r Z d) (n : ℕ) :
    Envelope i.1 n (tricom x y w X Y Z) (triBill w r n d) 1 :=
  (((((fixed_piece ha n).add (fixed_piece ha n)).add (slow_env hx hy hw ha n)).comm
    (tilt_env hx hy hw hb n) zero_le_one).comm (tilt_env hx hy hw hc n) zero_le_one).real _

end PlaneSpin
end Kitaev
