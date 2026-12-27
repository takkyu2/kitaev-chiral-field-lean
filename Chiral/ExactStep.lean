module

public import Chiral.LinkBand
public import Chiral.SpreadGate
public import Chiral.SitePath

/-!
# Exact inversion of frequencies across the three-state gap
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}

theorem gate_step (hL : 2 ≤ L) (hh : H.IsHermitian) (hf : Diagonalizes H D)
    (hk : K.IsHermitian) (hd : Diagonalizes K F)
    (hg : 0 < g) (hs : g ≤ E H 4-E H 3) (he : E K 3 < E K 4)
    (hv : Speed H 1 v) (ha : Layer H 1 a) (hdiff : Layer (K-H) 1 (a*t))
    (ht : 0 ≤ t) (hlin : 24*(linearBill (size L a v g)*t) ≤ g) :
    Connect (band D) (band F) (growth a v g) (size L a v g) t
      (24/g*quadraticBill (size L a v g)*t^2) := by
  let V := K-H
  let G := generator H D g V
  have hn : star G = -G := generator_skew _ _ _ (hk.sub hh)
  have hz : (1-band D)*(V+bracket H G)*band D = 0 := by
    rw [show V+bracket H G = channel H D g V from commutator_equation hh hf _ _]
    exact FinalStep.channel_cross hh hf hg hs _
  have hb := gate_size hh hv hf hg hdiff ha.nonneg ht
  have hdim : 4 ≤ Fintype.card (Space L) := (by decide : 4 ≤ 5).trans (five_le_dim L hL)
  have hw : ‖V‖ ≤ size L a v g*t :=
    hdiff.norm.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (size_ge _ _ _ _) ht))
  refine ⟨NormedSpace.exp G,gate hn hb (small_gate hh hv hf hg hdiff),?_⟩
  have hv' : H+V = K := by unfold V; abel
  simpa only [zero_mul,zero_add,← mul_assoc] using step_band (s := 0) hdim hh hf
    (by rw [hv']; exact hk) (D := F) (by rw [hv']; exact hd) hg hs (by rw [hv']; exact he)
    hn (ha.norm.trans (size_ge L a v g)) hw hb (by rw [hz,norm_zero,zero_mul]) hlin

variable {A : ℝ → Obs L} {C : Obs L → Prop}

theorem segment (hL : 2 ≤ L) (h : Route A C n a v g) (hg : 0 < g)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∃ U, Control U (growth a v g) (size L a v g) (y-x) ∧ low3 (A y) = dress U (low3 (A x)) := by
  let b := size L a v g
  let u := linearBill b
  refine Connect.mesh (Y := fun t => low3 (A t)) (d := g/(24*(|u|+1)))
    (c := 24/g*quadraticBill b) hx hxy hy (by positivity) ?_
  intro t w ht htw hw hδ
  have h₁ : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht,htw.trans hw⟩
  have h₂ : w ∈ Set.Icc (0:ℝ) 1 := ⟨ht.trans htw,hw⟩
  obtain ⟨D,hD,hs⟩ := low3_spec (h.herm t h₁)
  obtain ⟨F,hF,he⟩ := low3_spec (h.herm w h₂)
  rw [hs,he]
  have h₃ : 24*(u*(w-t)) ≤ g := by
    have hu := (le_div_iff₀ (by positivity : 0 < 24*(|u|+1))).mp hδ
    linarith only [hu,mul_le_mul_of_nonneg_right (le_abs_self u) (sub_nonneg.mpr htw),htw]
  exact gate_step hL (h.herm t h₁) hD (h.herm w h₂) hF hg (h.gap t h₁)
    (by linarith [h.gap w h₂]) (h.speed t h₁) (h.terms t h₁)
    (h.move t w ht htw hw).layer (sub_nonneg.mpr htw) h₃

end Continuation
end Kitaev
