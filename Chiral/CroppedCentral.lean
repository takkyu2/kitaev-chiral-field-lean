module

public import Chiral.Stabilizer
public import Chiral.CentralSign
public import Chiral.Cropped

/-!
# A cropped rotation is exactly invariant under exterior sector stabilizers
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

theorem stable_input (h : Away p l T) (hk : h.change k = k)
    (hX : Local (p,false) s X) (hs : s ≤ l) (e : Bit) :
    Commute (left (parityLift T e)) (observe k p X) := by
  have hz := dressed_comm h.unit ((h.on_sector k).trans (by rw [hk]))
  have hx := h.inside X (fun j hj => hX j (hs.trans_lt hj))
  exact (lift_input h.unit (h.on_leg (.inl (far p))) ((legs L).unit _)
    ((hz.mul_right hx.symm).mul_right hz) e).map left

theorem stable_generator (h : Away p l T) (hk : h.change k = k) (hr : 2*r ≤ l)
    (B : Op (Pin L)) :
    Commute (left (parityLift T (h.phase p))) (mix (copyC leg) (copyD leg) (crop p r B)) := by
  apply Commute.smul_right
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases hi : rad p (Patch.cell i) ≤ r
  · have he := h.on_leg i
    unfold Cross at he
    rw [stable_sign h hk i (by omega)] at he
    have hc := (grade_implementation (C := leg) (i := i) (e := h.phase p) h.unit he).map left
    exact (hc.mul_right (tensor_comm (lift_grade _ _).symm _).symm).smul_right _
  have he : crop p r B i j = 0 := by simp [crop,mul_assoc,pad_mul_entry,near,hi]
  rw [he,zero_smul]
  exact Commute.zero_right _

def Stable (p : Cell L) (l : ℕ) (k : Gauge L) (Y : Obs L) :=
  ∀ T, ∀ h : Away p l T, h.change k = k → Commute T Y

theorem stable_centered (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hX : Local (p,false) s X) (hs : s ≤ l) (hr : 2*r ≤ l) (hb : star B = B) :
    Stable p l k (centered k p P (crop p r B) X) := by
  intro T h hk
  have hz := dressed_comm h.unit ((h.on_sector k).trans (by rw [hk]))
  apply Commute.sub_right _ (hz.smul_right _)
  have hc := stable_generator h hk hr B
  have hw : Commute (left (parityLift T (h.phase p))) (spinTurn (crop p r B)) :=
    (hc.smul_right _).exp_right
  have hw' : Commute (left (parityLift T (h.phase p))) (star (spinTurn (crop p r B))) := by
    rw [spinTurn,rotate,flow_star (mix_star (copies (legs L)) (crop_star hb p r) (crop_symm B p r))]
    exact (hc.smul_right _).exp_right
  exact comm_top (slice_comm (atom_plus hp.proj (hp.rank_one hL hl hn))
    ((hw.mul_right (stable_input h hk hX hs _)).mul_right hw'))

end Soft
end Kitaev
