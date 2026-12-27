module

public import Chiral.TriadFourier
public import Chiral.MomentumEntry

/-!
# The sign and size of local transported chirality in any state of the band
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Paths Matter Effective Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y m σ : ℝ} {U R : Obs L} {F : Frame (Space L)}

theorem bundle_sum (hL : 2 ≤ L) (x y m : ℝ) (u : Bool → ℂ) :
    (∑ a : Axis, bundle (waveBasis L u) (samples L u (occupied x y m))
      (tip L (a+1)) (tip L a)) = moment x y m L u := by
  rw [← cyclic_sum hL]
  apply Finset.sum_congr rfl
  intro a _
  exact bundle_entry _ _ _ _ 1 1

theorem signed_bound (hL : 3 ≤ L) (hx : Near x) (hy : Near y) (hs : 0 < m*σ)
    (hu : U ∈ unitary (Obs L)) (ht : triplet U F (occupied x y m)) (hr : InBand F R) :
    3*(m*σ)/(4+6*|m|) ≤ σ*(mean R (dress U (operator L))).re := by
  obtain ⟨w,t,hw,hn,hp,h⟩ := ht.any_state hr
  have hL' : 2 ≤ L := by omega
  have he := covariance_sum hL' hu R
  simp_rw [h] at he
  rw [Finset.sum_comm] at he
  simp_rw [← Finset.mul_sum,bundle_sum hL'] at he
  have hpos : ∀ i, 0 ≤ w i := fun i => (hn i).1
  have hl := convex_bound hL hx hy hs hw hpos hp
  rw [he] at hl
  have hh (z : ℂ) : 2 * ((2:ℂ)⁻¹ * (Complex.I * z)).im = z.re := by
    norm_num [Complex.mul_im,Complex.mul_re]
    ring
  rwa [hh] at hl

theorem test (hL : 3 ≤ L) (hx : Near x) (hy : Near y) (hm : m ≠ 0)
    (hu : U ∈ unitary (Obs L)) (ht : triplet U F (occupied x y m)) (hr : InBand F R) :
    3*m^2/(4+6*|m|) ≤ m*(mean R (dress U (operator L))).re := by
  simpa only [sq] using signed_bound hL hx hy (mul_self_pos.mpr hm) hu ht hr

end Triad
end Kitaev
