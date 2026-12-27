module

public import Chiral.PlaneDisk
public import Chiral.PlaneRight

/-!
# Simultaneous large-volume and zero-mass filter for physical vacuum states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}


/-- No simplicity or nonzero mass is required of the marked vacuum. -/
structure Sample (x y : ℝ) where
  t : View
  even : Even t.side
  big : 2 ≤ t.side
  k : Gauge t.side
  flat : nflux k = 0
  m : ℝ
  small : |m| ≤ 1
  R : Obs t.side
  state : State R
  support : sector k * R = R
  zero : exactH t.side x y m * R = loopEnergy k x y m • R

open Topology

def plane (x y : ℝ) : Filter (Sample x y) :=
  comap Sample.t large ⊓ comap Sample.m (𝓝 0)

theorem inherit_size {p : View → Prop} (h : ∀ᶠ t in large, p t) :
    ∀ᶠ s in plane x y, p s.t := (h.comap Sample.t).filter_mono inf_le_left

theorem mass_goes : Tendsto Sample.m (plane x y) (𝓝 0) :=
  tendsto_iff_comap.mpr inf_le_right

theorem plane_large (n : ℕ) : ∀ᶠ s in plane x y, n ≤ s.t.side := inherit_size (eventually_large n)

theorem plane_width (hu : 0 < u) : ∀ᶠ s in plane x y, 1 ≤ (s.t.side:ℝ)*u := by
  filter_upwards [plane_large ⌈1/u⌉₊] with s hs
  exact (div_le_iff₀ hu).mp ((Nat.le_ceil _).trans (by exact_mod_cast hs))

namespace Sample
variable (s : Sample x y)

theorem plusR : State (plus s.R) := by
  refine ⟨nonneg_iff_posSemidef.mp ?_,?_⟩
  · exact block_pos (nonneg_iff_posSemidef.mpr s.state.1) le_rfl
  convert s.state.2 using 1
  simp [plus,trace,Fintype.sum_sum_type]

theorem vacuum (hu : 0 < u) :
    EmptyRows (gamma leg) (Shell.high s.k x y s.m u) (plus s.R) := by
  have he : form (gamma leg) (matrix s.k x y s.m) * plus s.R =
      loopEnergy s.k x y s.m • plus s.R := by
    have hv : form leg (matrix s.k x y s.m)*s.R = loopEnergy s.k x y s.m • s.R := by
      rw [← s.zero,← s.support,← mul_assoc,form_exact s.big,mul_assoc]
    simp [form_gamma,plus,fromBlocks_multiply,hv,fromBlocks_smul]
  intro j
  exact (Soft.low_rows (Soft.graded_legs (gamma_graded (legs s.t.side)))
    (matrix_star _ _ _ _) (matrix_skew _ _ _ _) (chart (matrix_star _ _ _ _))
    (show 0 < 2*u by positivity) j).mul (by unfold loopEnergy; linarith) he

def cut (u : ℝ) := Shell.high s.k x y s.m u
def half (u : ℝ) := s.cut u * s.cut u

theorem cut_star (u : ℝ) : star (s.cut u) = s.cut u := Chart.star_eval _ _

theorem norm_align (i : Strip) : ‖s.t.align s.k i‖ = 1 := by
  have h := congrArg norm (s.t.align_sq s.even s.flat i)
  rw [norm_mul,norm_one] at h
  nlinarith only [h,norm_nonneg (s.t.align s.k i)]

theorem gamma_norm (i : Strip) : ‖s.t.gammaAt s.k i‖ = 1 := by
  rw [View.gammaAt,norm_smul,s.norm_align,one_mul]
  exact Matter.unit_norm (((gamma_graded (legs _)).gen _).unit)

theorem gamma_herm (i : Strip) : star (s.t.gammaAt s.k i) = s.t.gammaAt s.k i := by
  rw [View.gammaAt,star_smul,gamma_star,s.t.align_real s.even s.flat]

def comb (u : ℝ) (i : Strip) := s.t.align s.k i • row (gamma leg) (s.half u) (s.t.pin i)

set_option maxHeartbeats 600000 in
theorem remainder (hx : Near x) (hy : Near y) (hu : 0 < u) (hv : u ≤ 1)
    (hL : 1 ≤ (s.t.side:ℝ)*u) (i : Strip)
    (X : Op (Space s.t.side ⊕ Space s.t.side)) (hn : ‖X‖ ≤ 1) :
    ‖mean (plus s.R) (s.t.gammaAt s.k i * X) -
      mean (plus s.R) (s.comb u i * X+X*s.comb u i)‖ ≤ amplitude u := by
  rw [comb,View.gammaAt,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,
    mean_smul,mean_smul,← mul_sub,norm_mul,s.norm_align,one_mul]
  exact small_remainder (s.vacuum hu) s.plusR (s.cut_star u) (gamma_graded (legs _)).gen
    (central_small s.even s.flat hx hy hu hv hL _) hn

end Sample

end PlaneSpin
end Kitaev
