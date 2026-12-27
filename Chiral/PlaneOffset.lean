module

public import Chiral.PlaneTone
public import Chiral.PlaneSquare

/-!
# Extracting the unit-modulus base phase of each external wave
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

omit [NeZero L] in
theorem disp_pow (hr : 2*r < L) (p : ZMod L) {m : ℤ} (hm : m.natAbs ≤ r)
    {α β : ℂ} (ha : α ≠ 0) (hb : β ≠ 0) :
    (α/β)^(Soft.offset p (p+m) r) = (α/β)^r * (α^m/β^m) := by
  rw [← zpow_natCast,cast_offset hr _ _ hm,add_comm,zpow_add₀ (div_ne_zero ha hb),
    zpow_natCast,div_zpow]

def basePhase (g : Gauge L) (p : Cell L) (r : ℕ) (x y : ℝ) (e : Bool) :=
  star (gaugePhase g p * ((Soft.apex x y e).1/twist g false)^r *
    ((Soft.apex x y e).2/twist g true)^r)

omit [NeZero L] in
theorem base_unit (g : Gauge L) (p : Cell L) (r : ℕ) (hx : Near x) (hy : Near y) (e : Bool) :
    ‖basePhase g p r x y e‖ = 1 := by
  have ht := Soft.apex_spec hx hy e
  simp [basePhase,Paths.gauge_unit g p,ht.1,ht.2.1,Paths.twist_norm]

theorem wave_eq (hl : Even L) (hg : nflux g = 0) (hr : 2*r < L)
    (p : Cell L) (hx : Near x) (hy : Near y) (e : Bool) (hq : size q ≤ r) :
    Soft.waveAt g p r (Soft.apex x y e).1 (Soft.apex x y e).2 (p+delta L q) =
      basePhase g p r x y e * tone x y e q * thread g p q := by
  have ht := Soft.apex_spec hx hy e
  have hv (l) : twist g l ≠ 0 := norm_ne_zero_iff.mp ((Paths.twist_norm g l).trans_ne one_ne_zero)
  have ha := disp_pow hr p.1 (max_le_iff.mp hq).1 (norm_ne_zero_iff.mp (ht.1.trans_ne one_ne_zero))
    (hv false)
  have hb := disp_pow hr p.2 (max_le_iff.mp hq).2 (norm_ne_zero_iff.mp (ht.2.1.trans_ne one_ne_zero))
    (hv true)
  rw [Soft.waveAt,basePhase,tone,← star_mul',← thread_real hl hg p q,← star_mul']
  congr 1
  rw [Soft.off,show (p+delta L q).1 = p.1+q.1 from rfl,
    show (p+delta L q).2 = p.2+q.2 from rfl]
  simp only [ha,hb,thread,theta]
  have hu := norm_ne_zero_iff.mp ((Paths.gauge_unit g p).trans_ne one_ne_zero)
  have hx' := hv false
  have hy' := hv true
  field_simp

theorem box_reindex (h : 2*r < L) (p : Cell L) (l : Bool)
    (F : Pin L → ℂ) :
    (∑ i ∈ Finset.univ.filter (fun i => i ∈ pins p r ∧ Soft.color i = l), F i) =
      ∑ o ∈ box r, F (Wick.point (p+delta L o,l)) := by
  symm
  refine Finset.sum_bij (fun o _ => Wick.point (p+delta L o,l)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro o ho
    have hd := (mem_box o).mp ho
    cases l <;> simp [Soft.color,Wick.point,mem_pins,Patch.cell,rad_delta h p hd,hd]
  · intro o ho q hq he
    have hv := congrArg (fun i => unwrap p (Patch.cell i) r) he
    have hc (c : Cell L) : Patch.cell (Wick.point (c,l)) = c := by cases l <;> rfl
    rw [hc,hc,unwrap_delta h p ((mem_box _).mp ho),unwrap_delta h p ((mem_box _).mp hq)] at hv
    exact hv
  intro i hi
  obtain ⟨_,hu,hc⟩ := Finset.mem_filter.mp hi
  refine ⟨unwrap p (Patch.cell i) r,(mem_box _).mpr (unwrap_size ((mem_pins i).mp hu)),?_⟩
  rw [unwrap_back,← hc]
  cases i <;> rfl

end PlaneSpin
end Kitaev
