module

public import Chiral.RouteRamp

/-!
# A family of microscopic terms with a Lipschitz coupling in each cell
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ} {C : Obs L → Prop}

abbrev SitePath (L : ℕ) [NeZero L] := Cell L → ℝ → Obs L

def put (T : SitePath L) (f : Cell L → ℝ) := ∑ p, T p (f p)

structure Regular (T : SitePath L) (a : ℝ) : Prop where
  herm : ∀ p t, t ∈ Set.Icc (0:ℝ) 1 → (T p t).IsHermitian
  atCell : ∀ p t, t ∈ Set.Icc (0:ℝ) 1 → Piece (p,false) 1 (T p t) a
  lip : ∀ p t u, t ∈ Set.Icc (0:ℝ) 1 → u ∈ Set.Icc (0:ℝ) 1 →
    ‖T p u - T p t‖ ≤ a * |u-t|

def SlowGap (T : SitePath L) (g : ℝ) := ∀ f, Slow f → g ≤ E (put T f) 4 - E (put T f) 3

def pace (a : ℝ) := cost 1 a (exp 2)

variable {T : SitePath L}

theorem Regular.nonneg (h : Regular T a) : 0 ≤ a :=
  (h.atCell 0 0 ⟨le_rfl,zero_le_one⟩).nonneg

theorem Regular.hermitian (h : Regular T a) {f : Cell L → ℝ} (hs : Slow f) :
    (put T f).IsHermitian := by
  unfold put IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl (fun p _ => (h.herm p _ (hs.1 p)).eq)

theorem Regular.layer (h : Regular T a) {f : Cell L → ℝ} (hs : Slow f) : Layer (put T f) 1 a :=
  ⟨_,rfl,fun p => h.atCell _ _ (hs.1 p)⟩

theorem Regular.route (h : Regular T a) (hg : SlowGap T g) {w : ℝ → Cell L → ℝ}
    (hw : ∀ t ∈ Set.Icc (0:ℝ) 1, Slow (w t))
    (hc : ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ 1 → ∀ p,
      |w u p - w t p| ≤ u-t ∧ (w u p = w t p ∨ Safe C (p,false) n)) :
    Route (fun t => put T (w t)) C n a (pace a) g := by
  refine ⟨fun t ht => h.hermitian (hw t ht),?_,fun t ht => h.layer (hw t ht),
    fun t ht => hg _ (hw t ht),?_⟩
  · intro t ht
    simpa only [pace,Nat.cast_one,mul_one,one_mul] using (h.layer (hw t ht)).speed
      (μ := 1) zero_le_one
  intro t u ht htu hu
  have hw₁ := (hw t ⟨ht,htu.trans hu⟩).1
  have hw₂ := (hw u ⟨ht.trans htu,hu⟩).1
  refine ⟨fun p => T p (w u p) - T p (w t p),?_,?_⟩
  · rw [put,put,Finset.sum_sub_distrib]
  intro p
  obtain ⟨hb,hk⟩ := hc t u ht htu hu p
  refine ⟨⟨(h.atCell p _ (hw₂ p)).loc.sub (h.atCell p _ (hw₁ p)).loc,
    (h.lip p _ _ (hw₁ p) (hw₂ p)).trans (mul_le_mul_of_nonneg_left hb h.nonneg)⟩,
    (h.herm p _ (hw₂ p)).sub (h.herm p _ (hw₁ p)),?_⟩
  exact hk.imp_left (fun he => by simp only [he,sub_self])

end Thermal
end Kitaev
