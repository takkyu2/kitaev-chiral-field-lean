module

public import Chiral.ChernReadout
public import Chiral.BerryChern
public import Chiral.TriadRead

/-!
# A smooth rank-one bulk projector with a uniquely determined oriented degree
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open MeasureTheory
open scoped Topology
variable {V W : Symbol} {a b : Fin 2} {u v : ℕ × ℕ} {ε : ℝ}

open scoped ContDiff

theorem line_of_mass (hx : Near x) (hy : Near y) {σ : ℝ} (h : 0 < κ * σ) :
    line x y κ σ := by
  have hk : κ ≠ 0 := left_ne_zero_of_mul h.ne'
  have hr := regular_occupied hx hy hk
  have hf : Continuous (curvature (occupied x y κ)) := by
    rw [(Berry.data hx hy hk).curvature_eq (Berry.represents hx hy hk)]
    exact (Berry.data hx hy hk).F_continuous
  refine ⟨hr,?_,?_,?_,hf,Berry.integral_degree hx hy hk,
    fun _ _ hL _ _ _ hu ht hr' => Triad.test hL hx hy hk hu ht hr',fun W hw he =>
    ⟨fun _ _ => symbol_ext hw hr he,chern_from_pairs hw hr he,
      Berry.congr_torus (fun _ _ => symbol_ext hw hr he)⟩⟩
  · intro z w hz hw
    have hd := delta_pos hx hy hk hz hw
    have hp : IsStarProjection (occupied x y κ z w) :=
      ⟨occupied_sq hd,occupied_star _ _ _ _ _⟩
    refine ⟨hd,hp,?_,symbol_eigen hd,occupied_smooth hd⟩
    apply Nat.cast_injective (R := ℂ)
    rw [← trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq,occupied_trace,Nat.cast_one]
  · obtain ⟨p,hp,hj⟩ := regular_value hx hy hk
    refine ⟨p,hp,?_⟩
    rcases mul_pos_iff.mp h with h|h
    · exact mul_pos h.2 (pos_of_mul_pos_right hj h.1.le)
    exact mul_pos_of_neg_of_neg h.2 (neg_of_mul_pos_right hj h.1.le)
  rw [chern_value hx hy hk]
  rcases mul_pos_iff.mp h with h|h
  · simp [h.1,h.2]
  simp [h.1.not_gt,h.2.not_gt]

end Effective
end Kitaev
