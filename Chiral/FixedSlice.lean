module

public import Chiral.SignedAverage

/-!
# Exact Wick formula in a massive slice at any center
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft PlaneSpin Effective
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {h : Gauge t.side} {u : t.side = L} {V : Effective.Symbol}
open MeasureTheory QuasiFree
open Schedule

structure Rooted (x y κ : ℝ) where
  t : View
  front : t.flip = false
  big : 2 ≤ t.side
  even : Even t.side
  k : Gauge t.side
  R : Obs t.side
  hp : Slice k x y κ R
  hn : R ≠ 0

namespace Rooted
variable (s : Rooted x y κ)

theorem state : State s.R := Swap.pure_state s.hp.proj (s.hp.rank_one s.big s.even s.hn)

theorem flat : nflux s.k = 0 := (s.hp.present s.hn).1

def sample (hm : |κ| ≤ 1) : Sample x y :=
  ⟨s.t,s.even,s.big,s.k,s.flat,κ,hm,s.R,s.state,s.hp.support,s.hp.action⟩

theorem exact_moment (h : NearModel x y κ) (hm : |κ| ≤ 1) (l : List Strip) :
    (s.sample hm).expect l =
      wick (gridEntry s.t.side (occupied x y κ) (twistPoint s.k)) l := by
  have hq := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit s.even s.flat h.hx h.hy h.mass)
  have he := (clamp_support (sector_proj _) (form_sector _ _) (s.hp.counts s.hn)).2.2
  have hem := (Swap.empty_iff hq).mpr (Swap.plus_kill he)
  have hr := Swap.plus_state s.hp.proj (s.hp.rank_one s.big s.even s.hn)
  change mean (plus s.R)
    (Kitaev.word l (fun i => s.t.align s.k i • (gamma leg ∘ s.t.pin) i)) = _
  rw [scale_word,mean_smul,wick_eq (gamma_graded (legs _)) hq hem hr,
    ← scale_wick,identify_entry s.even s.flat s.front h.hx h.hy h.mass]

theorem exact_chain (h : NearModel x y κ) (l : List Link) :
    mean s.R (s.t.chain l) =
      (-Complex.I)^l.length * wick (gridEntry s.t.side (occupied x y κ) (twistPoint s.k))
        (taps l) := by
  have hm := h.small.trans (Patch.maxMass_le _)
  exact ((s.sample hm).chain_read l).trans (congrArg (_ * ·) (s.exact_moment h hm _))

end Rooted

theorem theta_cont (r : Tile) : Continuous (fun z : Momentum => theta z.1 z.2 r) := by
  have h : ∀ (i : ℤ), Continuous (fun z : Circle => (z:ℂ)^i) := by
    intro i
    simp_rw [← Circle.coe_zpow]
    fun_prop
  exact ((h r.1).comp continuous_fst).mul ((h r.2).comp continuous_snd)

theorem signed_cont (hv : RegularSymbol V) (i j : Strip) : Continuous (signedKernel V i j) :=
  ((theta_cont _).mul (hv _ _)).mul (theta_cont _).star

end SpinLimit
end Kitaev
