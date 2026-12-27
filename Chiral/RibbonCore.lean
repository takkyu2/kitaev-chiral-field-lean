module

public import Chiral.RibbonBridge
public import Chiral.ThreeSheets

/-!
# A strip contraction exchanging the physical pair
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
variable {η B G : ℝ} {z : ℂ}

def density (x y m : ℝ) := Propagation.strength (exchange x y) 0 0 m
def margin (x y m : ℝ) := bulkGap x y m / 2
def budget (x y m : ℝ) := precision (density x y m) (margin x y m) (Patch.rate x y m)

theorem strength_layer (L : ℕ) [NeZero L] (x y m : ℝ) :
    Propagation.Layer (exactH L x y m) 1 (density x y m) :=
  Propagation.spin_layer _ _ _ _ _

theorem density_nonneg (x y m : ℝ) : 0 ≤ density x y m :=
  (strength_layer 2 x y m).nonneg

theorem margin_pos (hm : NearModel x y m) : 0 < margin x y m :=
  half_pos (gap_positive hm.hx hm.hy hm.mass)

theorem budget_decays (hm : NearModel x y m) : Decays (budget x y m) :=
  precision_decays (density_nonneg _ _ _) (margin_pos hm) (Patch.rate_pos hm.hx hm.hy hm.mass)

theorem Scales.energy (h : Scales L n) (x y m : ℝ) :
    ‖exactH L x y m‖ ≤ density x y m * ((n:ℝ)+1)^4 := by
  apply (strength_layer L x y m).norm.trans
  rw [mul_comm,show 4 = 2*2 from rfl,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.side _) (density_nonneg _ _ _)

/-- Exchange two vacuum rays, annihilate the other one, with a single phase choice. -/
def Exchange (a : Bool) (c : Triad (Space L)) (z : ℂ) (X : Obs L) (ε : ℝ) : Prop :=
  ‖act X (c 0) - z • c (partner a)‖ ≤ ε ∧
  ‖act X (z • c (partner a)) - c 0‖ ≤ ε ∧ act X (c (partner (!a))) = 0

set_option maxHeartbeats 800000 in
theorem Resolved.exchange (h : Resolved (band F) x y m c)
    (hm : NearModel x y m) (hl : Even L) (hL : sizeCut (exchange x y) m ≤ L)
    (hf : Diagonalizes (exactH L x y m) F) (hn : Scales L n) (a : Bool) :
    ∃ (z : ℂ) (V : Obs L), ‖z‖ = 1 ∧ Supported a 0 (n*4+2) V ∧
      V.IsHermitian ∧ ‖V‖ ≤ 1 ∧ Exchange a c z V (budget x y m n) := by
  let t := Patch.rate x y m
  have hg := margin_pos hm
  have hh : (exactH L x y m).IsHermitian := spinH_hermitian (size_ge hL) _ _ _ _
  obtain ⟨_,_,hw,_,hj⟩ := physical_levels hm.regime hl hL
  rw [norm_mass] at hj
  obtain ⟨hk,X,hs,hx,he,hu,hv⟩ := h.transfer (size_ge hL) hl hm hn a
  obtain ⟨hη,hb,_⟩ := allowance_spec t n
  have hw' := hw.trans ((hn.split x y m).trans hb)
  obtain ⟨hε,hδ,hG⟩ := precision_spec (density_nonneg x y m) hg t n
  have h₀ := (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn.energy x y m)
      (by norm_num : (0:ℝ) ≤ 4)) hη) (le_refl (3*allowance t n))).trans hG
  obtain ⟨z,hz,h₁,h₂⟩ := invert h.toBasis3 hs hx he hv hk hh hf (size_dim hL)
    (strength_layer L x y m) hg hj hw' h₀ hε hδ
  exact ⟨z,herm (z • X),hz,(hs.smul z).herm,herm_star _,
    (herm_size _).trans (by rwa [norm_smul,hz,one_mul]),h₁,h₂,zero_herm _ hu hv⟩

end Ribbon
end Kitaev
