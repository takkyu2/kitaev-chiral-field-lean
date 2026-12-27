module

public import Chiral.MainStatement

/-!
# A monotone choice of the exponent before taking large volumes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem step_limits : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem step_range (n : ℕ) : 0 < step n ∧ step n ≤ 1 := by
  unfold step
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

theorem step_decreasing : Antitone step := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

theorem right_limit : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- At a fixed size of the perturbation choose the first failed tolerance.
The test just before the failure still holds. The choice is independent of L. -/
theorem diagonal {P : ℕ → ℝ → Prop} (hp : ∀ n, ∀ᶠ q in 𝓝[>] 0, P n q) :
    ∃ f : ℝ → ℕ, AntitoneOn f (Set.Ioi 0) ∧ Tendsto f (𝓝[>] 0) atTop ∧
      ∀ᶠ q in 𝓝[>] 0, P (f q) q := by
  classical
  choose δ hδ hP using fun n => mem_nhdsGT_iff_exists_Ioo_subset.mp (hp n)
  let a (n : ℕ) := min (δ n) (step n)
  have ha (n : ℕ) : 0 < a n := lt_min (hδ n) (step_range n).1
  have hex (q : ℝ) (hq : 0 < q) : ∃ n : ℕ, a (n+1) ≤ q := by
    obtain ⟨n,hn⟩ := (step_limits.eventually_lt_const hq).exists
    exact ⟨n,(min_le_right _ _).trans ((step_decreasing (Nat.le_succ n)).trans hn.le)⟩
  let f (q : ℝ) := if h : 0 < q then Nat.find (hex q h) else 0
  have hit (q : ℝ) (hq : 0 < q) : a (f q + 1) ≤ q := by
    rw [show f q = Nat.find (hex q hq) by simp only [f,dite_eq_left hq]]
    exact Nat.find_spec (hex q hq)
  refine ⟨f,?_,?_,?_⟩
  · intro x hx y hy hxy
    change 0 < x at hx
    have h : 0 < y := hy
    rw [show f y = Nat.find (hex y h) by simp only [f,dite_eq_left h]]
    exact Nat.find_min' (hex y h) ((hit x hx).trans hxy)
  · apply tendsto_atTop.2
    intro N
    have h : ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ n ∈ Finset.range N, q < a (n+1) :=
      (eventually_all_finset _).mpr fun n _ => right_limit.eventually_lt_const (ha _)
    filter_upwards [self_mem_nhdsWithin,h] with q hq hh
    exact le_of_not_gt fun ht => (hh (f q) (Finset.mem_range.mpr ht)).not_ge (hit q hq)
  filter_upwards [self_mem_nhdsWithin,right_limit.eventually_lt_const (ha 0)] with q hq hu
  change 0 < q at hq
  have hb : q < a (f q) := by
    cases h : f q with
    | zero => exact hu
    | succ n =>
      rw [show f q = Nat.find (hex q hq) by simp only [f,dite_eq_left hq]] at h
      exact lt_of_not_ge (Nat.find_min (hex q hq) (show n < Nat.find (hex q hq) by omega))
  exact hP _ (show q ∈ Set.Ioo 0 (δ (f q)) from ⟨hq,hb.trans_le (min_le_left _ _)⟩)

end Claim.Boundary
end Kitaev
