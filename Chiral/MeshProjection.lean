module

public import Chiral.DriveMesh

/-!
# A fixed ordered product approximates the exact band projector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Frequency Scale Thermal Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {M : Drive} {j k n : ℕ} {g t u c b ε : ℝ}
variable {R H : Obs L} {D F : Frame (Space L)}

open NormedSpace

def gateSize (M : Drive) (g : ℝ) (L : ℕ) :=
  Continuation.size L M.bill (pace M.bill) g

def totalError (M : Drive) (g : ℝ) (L : ℕ) :=
  24/g * quadraticBill (gateSize M g L)

theorem whole_eq (M : Drive) (g : ℝ) (k j L : ℕ) [NeZero L] :
    whole (L := L) (gateTerm M g k) j =
      generator (atTime M L (before k j)) (base (atTime M L (before k j))) g
        (atTime M L (after k j) - atTime M L (before k j)) := by
  simp only [atTime,put,whole,gateTerm,← Finset.sum_sub_distrib,Frequency.generator,act_sum]

theorem gate_error (hL : 2 ≤ L) (hg : 0 < g) (hs : SlowGap (M.path : SitePath L) g)
    (hk : 0 < k) (hj : j < k) (hm : 24*(linearBill (gateSize M g L)*(k:ℝ)⁻¹) ≤ g) :
    ‖low3 (atTime M L (mark k (j+1))) -
      dress (exp (whole (gateTerm M g k) j)) (low3 (atTime M L (mark k j)))‖ ≤
        totalError M g L * ((k:ℝ)⁻¹)^2 := by
  have h₀ := before_bound k j
  have h₁ := after_bound hk j
  let A := atTime M L (before k j)
  let B := atTime M L (after k j)
  let V := B - A
  let G := generator A (base A) g V
  have hh : A.IsHermitian := atTime_herm M hL h₀
  have he : B.IsHermitian := atTime_herm M hL h₁
  have ha : g ≤ E A 4 - E A 3 := hs _ (uniform_slow L h₀)
  have hb : g ≤ E B 4 - E B 3 := hs _ (uniform_slow L h₁)
  have hf := (base_spec hh).1
  have hi := atTime_layer M hL h₀
  have hp := increment M hL hk j
  have hn : star G = -G := generator_skew _ _ _ (he.sub hh)
  have hz : (1-band (base A))*(V+bracket A G)*band (base A) = 0 := by
    rw [show V+bracket A G = channel A (base A) g V from commutator_equation hh hf _ _]
    exact FinalStep.channel_cross hh hf hg ha _
  have hw := gate_size hh (atTime_speed M hL h₀) hf hg hp hi.nonneg (by positivity)
  have hdim : 4 ≤ Fintype.card (Space L) := (by decide : 4 ≤ 5).trans (five_le_dim L hL)
  have hv : ‖V‖ ≤ gateSize M g L*(k:ℝ)⁻¹ :=
    hp.norm.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (Continuation.size_ge _ _ _ _) (by positivity)))
  have hadd : A+V = B := by unfold V; abel
  rw [whole_eq,show mark k j = before k j by rw [before,min_eq_left (by omega)],
    show mark k (j+1) = after k j by rw [after,min_eq_left (by omega)]]
  change ‖low3 B - dress (exp G) (low3 A)‖ ≤ _
  rw [(base_spec he).2,(base_spec hh).2,totalError]
  simpa only [gateSize,zero_mul,zero_add,← mul_assoc] using step_band (s := 0) hdim hh hf
    (by rw [hadd]; exact he) (D := base B) (by rw [hadd]; exact (base_spec he).1) hg ha
    (by rw [hadd]; linarith) hn (hi.norm.trans (Continuation.size_ge _ _ _ _)) hv hw
    (by rw [hz,norm_zero,zero_mul]) hm

theorem mesh_error (hL : 2 ≤ L) (hg : 0 < g) (hs : SlowGap (M.path : SitePath L) g)
    (hk : 0 < k) (hm : 24*(linearBill (gateSize M g L)*(k:ℝ)⁻¹) ≤ g) :
    ‖low3 (atTime M L 1) - dress (convoy M g k L) (low3 (atTime M L 0))‖ ≤
      totalError M g L * (k:ℝ)⁻¹ := by
  let Z : ℕ → Obs L := whole (gateTerm M g k)
  let P (i : ℕ) := low3 (atTime M L (mark k i))
  have h (i : ℕ) (hi : i ≤ k) : ‖P i - dress (ordered Z i) (P 0)‖ ≤
      i * (totalError M g L * ((k:ℝ)⁻¹)^2) := by
    induction i with
    | zero => simp [ordered,dress]
    | succ i ih =>
      have hu : exp (Z i) ∈ unitary (Obs L) := by
        simpa only [one_smul] using exp_unit (whole_skew (skew_term M g hL hk) i) 1
      rw [ordered,compose,Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*_)]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (dress (exp (Z i)) (P i)) _).trans
      rw [← dress_sub,norm_dress hu]
      exact add_le_add (gate_error hL hg hs hk hi hm) (ih (Nat.le_of_succ_le hi))
  have hn : (k:ℝ) ≠ 0 := by positivity
  have hv := h k le_rfl
  simp only [P,mark,div_self hn,Nat.cast_zero,zero_div] at hv
  exact hv.trans_eq (by field_simp)

end SpinLimit
end Kitaev
