module

public import Chiral.NodeTest

/-!
# Transfer of a vanishing plane response to a finite-volume anchor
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

def Pass (g : Gauge L) (a b : ℝ) (P : Obs L) (r : ℕ)
    (V : Cell L → Obs L) (d : ℝ) :=
  ∀ p, Soft.AtNodes g a b p r P (Soft.clip p r (V p)) d

def layout (A : Family) (L : ℕ) [NeZero L] : Cell L → Obs L := fun p => A ⟨L,p,false⟩

theorem Sound.cancel (hA : Sound a b A 0) (ha : Near a) (hb : Near b)
    (hv : Localized A (m+6) d) (hu : 0 < u) (he : 0 < ε) (r : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    ∀ (g : Gauge L) (P : Obs L) (x y κ : ℝ), Near x → Near y → κ ≠ 0 →
    |κ| ≤ 1 → Slice g x y κ P → P ≠ 0 → |x-a|+|y-b|+|κ| < u →
    Pass g a b P r (layout A L) (testPrice r m d u + ε) := by
  filter_upwards [hA.test ha hb hv hu he r,eventually_ge_atTop (2*r+2)] with L ht hL
  intro inst hl g P x y κ hx hy hk hm hp hn hs p
  have hb' : 2 ≤ L := by omega
  let s := sampleOf hb' hl hm hp hn p false
  apply s.at_nodes rfl (show 2*r < L by omega) ha hb
  intro e l f h
  have hh := ht hb' hl g P x y κ hx hy hk hm hp hn hs p false e l f h
  simp only [Pi.zero_apply,sub_zero] at hh
  exact hh

variable {V W : Cell L → Obs L}

theorem Pass.mono (h : Pass g a b P r V d) (he : d ≤ u) : Pass g a b P r V u :=
  fun p i j k l => (h p i j k l).trans he

theorem Pass.add (h : Pass g a b P r V d) (h' : Pass g a b P r W u) :
    Pass g a b P r (V+W) (d+u) := by
  intro p i j k l
  have hh : Soft.response g a b p r P (Soft.clip p r ((V+W) p)) i j k l =
      Soft.response g a b p r P (Soft.clip p r (V p)) i j k l +
      Soft.response g a b p r P (Soft.clip p r (W p)) i j k l := by
    simp only [expand_response,Pi.add_apply,Soft.clip,map_add,testJet,Soft.input,compressAt,
      mul_add,add_mul,mean_add,Finset.sum_add_distrib]
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add (h p i j k l) (h' p i j k l))

theorem Pass.scale (h : Pass g a b P r V d) {f : Cell L → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) :
    Pass g a b P r (fun p => f p • V p) d := by
  intro p i j k l
  have hh : Soft.response g a b p r P (Soft.clip p r (f p • V p)) i j k l =
      f p * Soft.response g a b p r P (Soft.clip p r (V p)) i j k l := by
    simp only [expand_response,Soft.clip,map_smul,testJet,Soft.input,compressAt,
      Matrix.mul_smul,Matrix.smul_mul,mean_smul,Finset.mul_sum,mul_left_comm (f p)]
  rw [hh,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf p)).trans (h p i j k l)

end PlaneSpin
end Kitaev
