module

public import Chiral.WholeSupport
public import Chiral.PlaneSquare

/-!
# Exact signed Clifford legs on every sufficiently large torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

theorem bar_comm (L : ℕ) [NeZero L] (i : Label) (p : Pin L) :
    Commute (star (stringLeg p)) (loops L i) := by
  have hc := congrArg star (loops_string L i p).eq
  rwa [star_mul,star_mul,show star (loops L i) = loops L i from (loops_reflect _ _).herm] at hc

theorem pair_eq (L : ℕ) [NeZero L] (i j : Label) :
    star (leg L i) * leg L j =
      loops L i * loops L j * (star (stringLeg (site L i)) * stringLeg (site L j)) := by
  rw [leg,leg,star_mul,show star (loops L i) = loops L i from (loops_reflect _ _).herm,
    (bar_comm _ _ _).eq,mul_assoc (loops L i),← mul_assoc _ (loops L j),
    (bar_comm _ _ _).eq,mul_assoc,mul_assoc]

theorem unit_leg (h : Majorana.Legs (stringLeg (L := L))) (i : Label) :
    leg L i ∈ unitary (Obs L) :=
  (unitary _).mul_mem (loops_reflect _ _).unit (h.unit _)

theorem skew_leg (h : Majorana.Legs (stringLeg (L := L))) (hne : site L i ≠ site L j) :
    star (leg L i) * leg L j = -(star (leg L j) * leg L i) := by
  rw [pair_eq,pair_eq,(loops_comm L i j).eq,h.skew _ _ hne,mul_neg]

omit [NeZero L] in
theorem decode_site {r : ℕ} (h : 2*r < L) (hi : PlaneSpin.size i.1 ≤ r)
    (hj : PlaneSpin.size j.1 ≤ r) (he : site L i = site L j) : i = j := by
  obtain ⟨u,a⟩ := i
  obtain ⟨v,b⟩ := j
  have hx : PlaneSpin.delta L u = PlaneSpin.delta L v ∧ a = b := by
    fin_cases a <;> fin_cases b <;>
      simp [site,Effective.side,PlaneSpin.delta] at he ⊢ <;> exact he
  have hf := congrArg (fun z => PlaneSpin.unwrap 0 (0+z) r) hx.1
  rw [PlaneSpin.unwrap_delta h 0 hi,PlaneSpin.unwrap_delta h 0 hj] at hf
  exact Prod.ext hf hx.2

theorem eventual_site (hne : i ≠ j) : ∀ᶠ L : ℕ in atTop, site L i ≠ site L j := by
  filter_upwards [eventually_gt_atTop (2*max (PlaneSpin.size i.1) (PlaneSpin.size j.1))] with L h
  exact fun he => hne (decode_site h (le_max_left _ _) (le_max_right _ _) he)

end BulkCAR
end Kitaev
