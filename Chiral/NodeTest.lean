module

public import Chiral.NodeChange

/-!
# The finite nodal test after simultaneous changes of the couplings and mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

open Scale Propagation

def testPrice (r m : ℕ) (d u : ℝ) :=
  16*10^18*((r:ℝ)+1)^8*u*d+2*allowance d m r

theorem Sound.test (hA : Sound a b A M) (ha : Near a) (hb : Near b)
    (hv : Localized A (m+6) d) (hu : 0 < u) (he : 0 < ε) (r : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (hL : 2 ≤ L) (hl : Even L),
    ∀ (g : Gauge L) (P : Obs L) (x y κ : ℝ), Near x → Near y → κ ≠ 0 →
    ∀ (hm : |κ| ≤ 1) (hp : Slice g x y κ P) (hn : P ≠ 0),
      |x-a|+|y-b|+|κ| < u → ∀ (p : Cell L) (c e l f h : Bool),
      ‖(sampleOf hL hl hm hp hn p c).formAt a b r
        (Soft.clip p r (A ⟨L,p,c⟩)) e l f h-M e l f h‖ ≤ testPrice r m d u + ε := by
  obtain ⟨n,δ,hδ,hq⟩ := plane_iff.mp (hA.close ha hb hv he r)
  obtain ⟨v,hv⟩ := view_iff.mp hv
  filter_upwards [mesh (show 0 < 6*u by positivity),eventually_ge_atTop (2^246),
    eventually_ge_atTop v,eventually_ge_atTop n,eventually_ge_atTop (2*r+2)]
    with L hh h₀ h₁ h₂ h₃
  intro inst hL hl g P x y κ hx hy hk hm hp hn hs p c e l f h
  let τ := min (Patch.maxMass 80) (min (δ/2) (u-(|x-a|+|y-b|+|κ|)))
  have ht : 0 < τ := lt_min (Patch.maxMass_pos _) (lt_min (by positivity) (sub_pos.mpr hs))
  have hb' : |τ| ≤ Patch.maxMass 80 := by rw [abs_of_pos ht]; exact min_le_left _ _
  have hu' : |τ| ≤ 1 := hb'.trans (Patch.maxMass_le _)
  have ht' : |τ| < δ := by
    rw [abs_of_pos ht]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hs' : shiftSize x y κ a b τ ≤ u := by
    have hh : τ ≤ u-(|x-a|+|y-b|+|κ|) := (min_le_right _ _).trans (min_le_right _ _)
    unfold shiftSize
    linarith only [hh,abs_sub κ τ,abs_of_pos ht]
  obtain ⟨Q,hr,ho⟩ := new_slice h₀ hl ha hb ht.ne' hb' hp hn
  let X := A ⟨L,p,c⟩
  let s := sampleOf hL hl hu' hr ho p c
  have hX : Envelope p (m+6) X d 1 := hv ⟨L,p,c⟩ h₁
  have hf := form_shift hL hl hx hy hk hm hp hn ha hb ht.ne' hu' hr ho hu.le hs'
    hh (show r < L/2 by omega) (cut_spec (p,false) r X).1 c e l f h
  have hd := (cut_spec (p,false) r X).2.2.1.trans hX.norm
  have hq' := hq s h₂ ht' e l f h
  have ha' := s.clip_cost ha hb (X := X) hX r e l f h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.formAt a b r (Soft.clip p r X) e l f h) _).trans
  apply (add_le_add hf ((norm_sub_le_norm_sub_add_norm_sub _ (s.formAt a b r X e l f h) _).trans
    (add_le_add ha' hq'))).trans
  unfold testPrice
  have he := mul_le_mul_of_nonneg_left hd (show 0 ≤ 16*10^18*((r:ℝ)+1)^8*u by positivity)
  change 16*10^18*((r:ℝ)+1)^8*u*‖Propagation.cut (p,false) r X‖ + _ ≤ _
  linarith only [he]

end PlaneSpin
end Kitaev
