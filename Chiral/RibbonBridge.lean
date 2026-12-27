module

public import Chiral.RibbonScales
public import Chiral.RibbonLeak
public import Chiral.FinalClear

/-!
# A transfer with uniformly small leakage from the reference band
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Schedule Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {F : Frame (Space L)} {c : Triad (Space L)} {H : Obs L}
variable {η B G : ℝ}

def Compatible (a : Bool) (r : ℕ) (α β : Ket (Space L)) (η : ℝ) : Prop :=
    ∀ Y : Obs L, Supported a 0 (r+2) Y →
      ‖mean (pure β) Y - mean (pure α) Y‖ ≤ η*‖Y‖

theorem Resolved.transfer (h : Resolved P x y m c) (hL : 2 ≤ L) (hl : Even L)
    (hm : NearModel x y m) (hn : Scales L n) (a : Bool) :
    let r := n*4+2
    let η := allowance (Patch.rate x y m) n
    Compatible a r (c 0) (c (partner a)) η ∧
    ∃ X : Obs L, Supported a 0 r X ∧ ‖X‖ ≤ 1 ∧ ‖act X (c 0) - c (partner a)‖ ≤ η ∧
      act X (c (partner (!a))) = 0 ∧ act (star X) (c (partner (!a))) = 0 := by
  obtain ⟨he,h₁,h₂⟩ := allowance_spec (Patch.rate x y m) n
  have hc := hn.bound x y m
  have hv {Y : Obs L} {w : Cell L} (hy : Y ∈ exterior (strip a w (n*4+2))) :=
    h.common a hL hl hm.hx hm.hy hm.mass (hm.small.trans (Patch.maxMass_le _)) hn.cut hy
  obtain ⟨hu,hv',hw⟩ := h.parity a
  refine ⟨fun Y hy => (hv (hy.opposite hL hn.distant)).trans
      (mul_le_mul_of_nonneg_right (hc.trans h₁) (norm_nonneg _)),?_⟩
  apply squeeze ((parity_supported a _).enlarge (Nat.zero_le _)) (parity_reflect a 0) hu hv' hw he
  exact fun Y hy => (hv hy).trans (mul_le_mul_of_nonneg_right (hc.trans h₂) (norm_nonneg _))


section
variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
variable {D : Frame d} {b : Triad d} {T V : Op d}

theorem combine (h : Basis3 (band D) b) (hx : ‖V‖ ≤ 1)
    (he : ‖act V (b 0) - b (partner a)‖ ≤ η)
    (hz : act (star V) (b (partner (!a))) = 0)
    (hr : InBand D (pure (b (partner a))))
    (hh : T.IsHermitian) (hf : Diagonalizes T D) (hd : 4 ≤ Fintype.card d)
    (hg : 0 < G) (hg' : G ≤ E T 4-E T 3) (hw : E T 3-E T 1 ≤ η)
    (hb : 4 * ‖T‖ * η + 3 * η ≤ G*δ) (hε : 0 ≤ ε) (hδ : η + (5*η+δ) ≤ ε^2)
    (h1 : ‖mean (pure (b (partner a))) V - mean (pure (b 0)) V‖ ≤ η*‖V‖)
    (h2 : ‖mean (pure (b (partner a))) (star V * V) - mean (pure (b 0)) (star V * V)‖ ≤
      η*‖star V * V‖)
    (h3 : ‖mean (pure (b (partner a))) (star V * Frequency.bracket T V) -
      mean (pure (b 0)) (star V * Frequency.bracket T V)‖ ≤ η*‖star V * Frequency.bracket T V‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖act (herm (z • V)) (b 0) - z • b (partner a)‖ ≤ ε ∧
      ‖act (herm (z • V)) (z • b (partner a)) - b 0‖ ≤ ε := by
  have hu := leakage hh hf hd (h.normal 0) (h.normal (partner a))
    (h.fixes_ray 0) (h.fixes_ray (partner a)) hr hg hg' hw hx he h3 hb
  have hy := reverse_bound (h.normal 0) (h.normal (partner a))
    (h.orth 0 (partner a) (partner_ne a).symm) (band_proj D) (h.sum_pair a) hz hx he h1 h2 hu
  exact transfer_pair (h.normal 0) (h.normal (partner a)) hx he hy hδ hε

end

theorem invert (h : Basis3 (band F) c)
    (hs : Supported a 0 r X) (hx : ‖X‖ ≤ 1)
    (he : ‖act X (c 0) - c (partner a)‖ ≤ η)
    (hz : act (star X) (c (partner (!a))) = 0)
    (hm : Compatible a r (c 0) (c (partner a)) η)
    (hh : H.IsHermitian) (hf : Diagonalizes H F) (hd : 4 ≤ Fintype.card (Space L))
    (hl : Propagation.Layer H 1 B)
    (hg : 0 < G) (hg' : G ≤ E H 4-E H 3) (hw : E H 3-E H 1 ≤ η)
    (hb : 4 * ‖H‖ * η + 3 * η ≤ G*δ) (hε : 0 ≤ ε) (hδ : η + (5*η+δ) ≤ ε^2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖act (herm (z • X)) (c 0) - z • c (partner a)‖ ≤ ε ∧
      ‖act (herm (z • X)) (z • c (partner a)) - c 0‖ ≤ ε := by
  have ht := hs.enlarge (Nat.le_add_right r 2)
  have ht' := hs.layer hl
  rw [Nat.mul_one] at ht'
  exact combine (a := a) h hx he hz (h.low (partner a)) hh hf hd hg hg' hw hb hε hδ
    (hm _ ht) (hm _ (ht.star.mul ht)) (hm _ (ht.star.mul ht'))

end Ribbon
end Kitaev
