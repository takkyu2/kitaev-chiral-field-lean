module

public import Chiral.NodeOdd
public import Chiral.SpinRatio
public import Chiral.EchoFilter

/-!
# Isolating a far A site leaves an exact silent mode on the spin sector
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

def loose (i : Site L) := ∑ a, arm i a
def severed (i : Site L) := exactH L 1 1 0 + loose i

theorem loose_herm (i : Site L) : (loose i).IsHermitian := by
  simp only [loose,Matrix.IsHermitian,conjTranspose_sum,(arm_reflect _ _).herm.eq]

theorem severed_herm (i : Site L) : (severed i).IsHermitian :=
  (static_all 1 1 L).add (loose_herm _)

variable {W : Obs L}

theorem exact_on_sector (h : Wick.Same (sector g) V W) (hv : V.IsHermitian) :
    Commute V (sector g) := by
  have ht : sector g * (V * sector g) = V * sector g := by
    rw [h.action,← mul_assoc,← h.stable.eq,mul_assoc,(sector_proj g).isIdempotentElem.eq]
  have hh := congrArg star ht
  rw [star_mul,star_mul,(sector_herm _).star_eq,hv.star_eq,mul_assoc,ht] at hh
  exact hh

theorem on_sector (h : Wick.Same (sector g) V W) (hv : V.IsHermitian)
    (hc : Commute X (sector g)) (hh : Commute X W) :
    Commute (X*sector g) V := by
  change _ * _ = _ * _
  rw [mul_assoc,(exact_on_sector h hv).symm.eq,h.action,← mul_assoc,hh.eq,mul_assoc,
    hc.eq,← mul_assoc,← h.action,mul_assoc,← hc.eq]

theorem arrow_away (hp : periodic g) (hf : Silent i f) (hj : Silent j f)
    (hne : j ≠ i) (hr : ∀ a, j ≠ nbr i a) (a : Axis) :
    Commute (Wick.pivot g f j) (linkAt (rails g) i a) := by
  have hu := rail_legs hp
  have hh (k : Site L) (hk : f k = 0) (h : j ≠ k) :
      arrow (rails g) f j * arrow (rails g) f k =
      -(arrow (rails g) f k * arrow (rails g) f j) := by
    rw [arrow,arrow,attach_mul (wave_unit hu hf.2.1) (spoke_herm hu hj.2.2.1),
      attach_mul (wave_unit hu hf.2.1) (spoke_herm hu hk),hu.skew _ _ h]
  rw [hf.link hu]
  apply Commute.smul_right
  change arrow (rails g) f j * _ = _
  rw [← mul_assoc,hh _ hf.2.2.1 hne,neg_mul,mul_assoc,hh _ (hf.2.2.2 a) (hr a),
    mul_neg,neg_neg,mul_assoc]
  rfl

theorem arrow_sector (_hf : Silent j f) (g : Gauge L) :
    Commute (Wick.pivot g f j) (sector g) :=
  attach_comm (sector_herm _) (wave_commute (rail_comm g) _) (rail_comm _ _)

theorem severed_comm (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (hj : Silent j f) :
    Commute (Wick.pivot g f j * sector g) (severed j) := by
  let E := loopEnergy g 1 1 0
  let B := ∑ a, linkAt (rails g) j a
  have hh : Wick.Same (sector g) (loose j) B := by
    refine ⟨?_,Commute.sum_left _ _ _ (fun a _ => rail_link_comm g j a)⟩
    simp [loose,B,Finset.sum_mul,rail_arm hl hg hp]
  have he : Wick.Same (sector g) (exactH L 1 1 0) (kinetic g+E • (1:Obs L)) := by
    have ht := kinetic_sector hL hl hg hp
    rw [Coupled.offsetH,sub_mul] at ht
    refine ⟨by rw [add_mul,ht]; unfold E; abel,?_⟩
    rw [kinetic_eq hl hg hp]
    exact ((form_sector _ _).sub_left ((Commute.one_left _).smul_left _)).add_left
      ((Commute.one_left _).smul_left _)
  apply on_sector (he.add hh) (severed_herm _) (arrow_sector hj _)
  have hs : Wick.pivot g f j * kinetic g * Wick.pivot g f j = kinetic g + (2:ℂ) • B :=
    hj.spread (rail_legs hp) E
  have hb : Wick.pivot g f j * B * Wick.pivot g f j = -B := by
    simp only [B,Wick.pivot,Finset.mul_sum,Finset.sum_mul,hj.flips (rail_legs hp),Finset.sum_neg_distrib]
  have hsq : Wick.pivot g f j * Wick.pivot g f j = 1 :=
    (spoke_reflect (rail_legs hp) hj.2.1 hj.2.2.1).sq
  have hu : Commute (Wick.pivot g f j) (kinetic g+B) := by
    have hv : Wick.pivot g f j * (kinetic g+B) * Wick.pivot g f j = kinetic g+B := by
      rw [mul_add,add_mul,hs,hb,two_smul]; abel
    have hm := congrArg (· * Wick.pivot g f j) hv
    rwa [mul_assoc _ (Wick.pivot g f j) (Wick.pivot g f j),hsq,mul_one] at hm
  rw [add_right_comm]
  exact hu.add_right ((Commute.one_right _).smul_right _)

end PlaneSpin
end Kitaev
