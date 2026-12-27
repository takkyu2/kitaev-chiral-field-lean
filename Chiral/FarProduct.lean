module

public import Chiral.SilentMatch

/-!
# Products admitting a commuting approximation with sixth order accuracy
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

namespace Orbit
variable {U V W S : Sheet}

def UniformSheet (U : Sheet) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ o, ‖U o‖ ≤ c

theorem UniformSheet.add (h : UniformSheet U) (k : UniformSheet V) :
    UniformSheet (fun o => U o+V o) := by
  obtain ⟨c,hc,hu⟩ := h
  obtain ⟨d,hd,hv⟩ := k
  exact ⟨c+d,add_nonneg hc hd,fun o => (norm_add_le _ _).trans (add_le_add (hu o) (hv o))⟩

theorem UniformSheet.smul (h : UniformSheet U) (a : ℝ) :
    UniformSheet (fun o => a • U o) := by
  obtain ⟨c,hc,hu⟩ := h
  exact ⟨‖a‖*c,by positivity,fun o => by rw [norm_smul]; gcongr; exact hu o⟩

theorem UniformSheet.mul (h : UniformSheet U) (k : UniformSheet V) :
    UniformSheet (fun o => U o*V o) := by
  obtain ⟨c,hc,hu⟩ := h
  obtain ⟨d,hd,hv⟩ := k
  exact ⟨c*d,mul_nonneg hc hd,fun o => (norm_mul_le _ _).trans
    (mul_le_mul (hu o) (hv o) (norm_nonneg _) hc)⟩

theorem Fades.add (h : Fades U V) (k : Fades W S) :
    Fades (fun o => U o+W o) (fun o => V o+S o) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  refine ⟨c+d,?_⟩
  filter_upwards [hc,hd] with o hu hv
  rw [add_sub_add_comm]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
  rw [add_mul]
  exact add_le_add hu hv

theorem Fades.smul (h : Fades U V) (a : ℝ) :
    Fades (fun o => a • U o) (fun o => a • V o) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨‖a‖*c,?_⟩
  filter_upwards [hc] with o ho
  rw [← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ho (norm_nonneg _)

theorem Fades.mul (h : Fades U V) (k : Fades W S)
    (hv : UniformSheet V) (hw : UniformSheet W) :
    Fades (fun o => U o*W o) (fun o => V o*S o) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  obtain ⟨a,ha,hs⟩ := hv
  obtain ⟨b,hb,ht⟩ := hw
  refine ⟨c*b+a*d,?_⟩
  filter_upwards [hc,hd] with o hu hf
  apply (mul_le_mul_of_nonneg_right
    (norm_sub_le_norm_sub_add_norm_sub _ (V o*W o) _) (by positivity)).trans
  rw [← sub_mul,← mul_sub,add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)).trans
    rw [mul_right_comm]
    exact mul_le_mul hu (ht o) (norm_nonneg _) (le_trans (by positivity) hu)
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)).trans
  rw [mul_assoc]
  exact mul_le_mul (hs o) hf (by positivity) ha

def Protected (U : Sheet) := UniformSheet U ∧
  ∃ W, UniformSheet W ∧ Fades W U ∧ ∀ o : Orbit, o.watches (W o)

theorem Protected.add (h : Protected U) (k : Protected V) : Protected (fun o => U o+V o) := by
  obtain ⟨hu,W,hw,hf,hx⟩ := h
  obtain ⟨hv,S,hs,hg,hy⟩ := k
  exact ⟨hu.add hv,_,hw.add hs,hf.add hg,fun o => (hx o).add_left (hy o)⟩

theorem Protected.mul (h : Protected U) (k : Protected V) : Protected (fun o => U o*V o) := by
  obtain ⟨hu,W,hw,hf,hx⟩ := h
  obtain ⟨hv,S,hs,hg,hy⟩ := k
  exact ⟨hu.mul hv,_,hw.mul hs,hf.mul hg hu hs,fun o => (hx o).mul_left (hy o)⟩

theorem Protected.smul (h : Protected U) (a : ℝ) : Protected (fun o => a • U o) := by
  obtain ⟨hu,W,hw,hf,hx⟩ := h
  exact ⟨hu.smul a,_,hw.smul a,hf.smul a,fun o => (hx o).smul_left _⟩

theorem Protected.neg (h : Protected U) : Protected (fun o => -U o) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem Protected.comm (h : Protected U) (k : Protected V) :
    Protected (fun o => bracket (U o) (V o)) := by
  simpa only [bracket,sub_eq_add_neg] using (h.mul k).add (k.mul h).neg

end Orbit

end PlaneSpin
end Kitaev
