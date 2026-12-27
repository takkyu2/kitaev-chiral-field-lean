module

public import Chiral.FullDrive
public import Chiral.MassMotion

/-!
# The physical cubic coefficient in arbitrary exchange units
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B h : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}

def cubic (K : Triple) := fieldMass (ratio K 0) (ratio K 1) / K 2^2

def radius := min (1/80) (patchRadius/8)
def Cube (K : Triple) := ∀ i, |K i-1| ≤ 1/40
def Around (K : Triple) := ∀ i, |K i-1| < radius

theorem radius_pos : 0 < radius := lt_min (by norm_num) (by have := patchRadius_pos; positivity)

theorem Around.cube (h : Around K) : Cube K :=
  fun i => (h i).le.trans (le_trans (min_le_left _ _) (by norm_num))

theorem Cube.side (h : Cube K) (i : Axis) : 1/2 ≤ K i ∧ K i ≤ 2 := by
  have hh := abs_le.mp (h i)
  constructor <;> linarith

theorem Cube.pos (h : Cube K) (i : Axis) : 0 < K i := by linarith [(h.side i).1]

theorem Cube.square (h : Cube K) : 1/4 ≤ K 2^2 ∧ K 2^2 ≤ 4 := by
  constructor
  · nlinarith [(h.side 2).1]
  nlinarith [(h.side 2).2,h.pos 2]

theorem Cube.ratio_error (h : Cube K) (hδ : ∀ i, |K i-1| ≤ d) (i : Axis) :
    |ratio K i-1| ≤ 4*d := by
  have h₀ := (abs_nonneg _).trans (hδ i)
  rw [ratio,div_sub_one (h.pos 2).ne',abs_div,abs_of_pos (h.pos 2),div_le_iff₀ (h.pos 2)]
  have ht := abs_sub_le (K i) 1 (K 2)
  rw [abs_sub_comm 1] at ht
  linarith only [ht,hδ i,hδ 2,mul_le_mul_of_nonneg_left (h.side 2).1 h₀]

theorem Cube.near (h : Cube K) (i : Axis) : Near (ratio K i) := by
  have hh := abs_le.mp (h.ratio_error h i)
  constructor <;> linarith

theorem Cube.ratio_move (h : Cube K) (k : Cube B) (hd : ∀ i, |K i-B i| ≤ d) (i : Axis) :
    |ratio K i-ratio B i| ≤ 6*d := by
  have h₀ := (abs_nonneg _).trans (hd i)
  have he : (ratio K i-ratio B i)*K 2 = (K i-B i) - ratio B i * (K 2-B 2) := by
    unfold ratio
    have := h.pos 2
    have := k.pos 2
    field_simp
    ring
  have hh : |ratio B i| ≤ 2 := abs_le.mpr ⟨by linarith [(k.near i).1],by linarith [(k.near i).2]⟩
  have hu := abs_sub (K i-B i) (ratio B i * (K 2-B 2))
  rw [← he,abs_mul,abs_of_pos (h.pos 2),abs_mul] at hu
  have hv := mul_le_mul hh (hd 2) (abs_nonneg _) (by norm_num)
  linarith only [hu,hv,hd i,mul_le_mul_of_nonneg_left (h.side 2).1
    (abs_nonneg (ratio K i-ratio B i))]

theorem Cube.ratios (h : Cube K) (k : Cube B) (hd : ∀ i, |K i-B i| ≤ d) :
    stepSize (ratio K 0) (ratio K 1) (ratio B 0) (ratio B 1) ≤ 12*d := by
  unfold stepSize
  linarith only [h.ratio_move k hd 0,h.ratio_move k hd 1]

theorem Around.test (h : Around K) : stepSize (ratio K 0) (ratio K 1) 1 1 ≤ patchRadius := by
  have hh := h.cube.ratio_error (d := radius) fun i => (h i).le
  have ht : radius ≤ patchRadius/8 := min_le_right _ _
  unfold stepSize
  linarith only [hh 0,hh 1,ht]

theorem Around.certified (h : Around K) : 487 ≤ cubic K*K 2^2 ∧ cubic K*K 2^2 ≤ 929 := by
  rw [cubic,div_mul_cancel₀ _ (pow_ne_zero _ (h.cube.pos 2).ne')]
  exact (fieldMass_open h.test).2.2

theorem Around.positive (h : Around K) : 0 < cubic K :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h.certified.1) (sq_nonneg _)

theorem cubic_unit : 488 ≤ cubic 1 ∧ cubic 1 ≤ 928 := by
  simpa [cubic,ratio] using fieldMass_certified

theorem Cube.node (h : Cube K) : 1 ≤ nodeFactor K ∧ nodeFactor K ≤ 3 :=
  strength_bounds (h.near _) (h.near _)

theorem Cube.coeff_bound (h : Cube K) : |cubic K| ≤ 4*massFee := by
  rw [cubic,abs_div,abs_of_nonneg (sq_nonneg (K 2)),div_le_iff₀ (pow_pos (h.pos _) _)]
  apply (fieldMass_bound (h.near _) (h.near _)).trans
  change massFee ≤ _
  linarith only [mul_le_mul_of_nonneg_left h.square.1 massFee_nn]

def coeffLip := 4*(12*massLip+16*massFee)

theorem coeffLip_pos : 0 < coeffLip := by
  have := massFee_nn
  have := massLip_pos
  unfold coeffLip
  positivity

theorem Cube.cubic_eq (h : Cube K) :
    cubic K*K 2^2 = fieldMass (ratio K 0) (ratio K 1) :=
  div_mul_cancel₀ _ (pow_ne_zero _ (h.pos _).ne')

theorem Cube.change (h : Cube K) (k : Cube B) (hd : ∀ i, |K i-B i| ≤ d) :
    |cubic K-cubic B| ≤ coeffLip*d := by
  have hx : |K 2+B 2| ≤ 4 := by
    rw [abs_of_pos (add_pos (h.pos 2) (k.pos 2))]
    linarith [(h.side 2).2,(k.side 2).2]
  have he : |K 2^2-B 2^2| ≤ d*4 := by
    rw [sq_sub_sq,abs_mul,mul_comm d]
    exact mul_le_mul hx (hd 2) (abs_nonneg _) (by norm_num)
  have hh := mul_le_mul k.coeff_bound he (abs_nonneg _)
    (mul_nonneg (by norm_num) massFee_nn)
  have hf := (fieldMass_lip (h.near 0) (h.near 1) (k.near 0) (k.near 1)).trans
    (mul_le_mul_of_nonneg_left (h.ratios k hd) massLip_pos.le)
  rw [← h.cubic_eq,← k.cubic_eq] at hf
  have hid : (cubic K-cubic B)*K 2^2 =
      cubic K*K 2^2-cubic B*B 2^2-cubic B*(K 2^2-B 2^2) := by ring
  have hv := abs_sub (cubic K*K 2^2-cubic B*B 2^2) (cubic B*(K 2^2-B 2^2))
  rw [← hid,abs_mul,abs_of_nonneg (sq_nonneg (K 2)),abs_mul] at hv
  unfold coeffLip
  linarith only [hv,hh,hf,mul_le_mul_of_nonneg_left h.square.1 (abs_nonneg (cubic K-cubic B))]

theorem cubic_lipschitz (h : Around K) (k : Around B) :
    |cubic K-cubic B| ≤ coeffLip*dist K B :=
  h.cube.change k.cube fun i => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist K B i

end WeakSpin
end Kitaev
