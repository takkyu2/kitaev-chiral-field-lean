module

public import Chiral.SignalResolution

/-!
# Orientation from two finite-volume observations with specified error
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

/-- Each of two observed gaps can err by K q^(r+3τ). A resolved half-difference
gives the orientation, estimates the central fourth gap and certifies the phase.
The threshold in size can depend on the input, never on the observations. -/
theorem Mixed.resolved (h : Mixed ρ g) (hg : Calibration ρ g)
    (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
      0 < Q.energy → Window ρ Q.axes → 0 < Q.q → Q.q < δ →
      ∀ᶠ n in atTop, ∀ x y : ℝ,
        |x-fourthGap (bias Q 27) n| ≤ Q.energy*Q.q^(r+3*τ) →
        |y-fourthGap (bias Q (-27)) n| ≤ Q.energy*Q.q^(r+3*τ) →
        let s := (x-y)/2
        c*Q.energy*Q.q^r ≤ |s| →
          0 < s*signedMass g Q ∧ |fourthGap Q n / |s| - 1| ≤ A*Q.q^(3*τ) ∧
          Phase Q (mixedMass g Q) (A*Q.q^(3*τ)) s := by
  obtain ⟨h₁,h₂⟩ := resolution_exponent hr ht he
  obtain ⟨A,δ,hA,hδ,ha⟩ := h.contrast_estimate hg h₁ h₂
  obtain ⟨B,δ',hB,hδ',hb⟩ := h (c/24) r τ (by positivity) hr ht he
  let D := (A+1)/c
  have hD : 0 < D := by unfold D; positivity
  have hv : Tendsto (fun q : ℝ => D*q^(3*τ)) (𝓝[>] 0) (𝓝 0) :=
    vanishing_power D (by positivity) (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨ε,hε,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hv.eventually_lt_const (half_pos zero_lt_one))
  refine ⟨D + 2*B*25^τ,min δ (min δ' ε),by positivity,lt_min hδ (lt_min hδ' hε),?_⟩
  intro Q hk hw hq hq'
  simp only [lt_min_iff] at hq'
  obtain ⟨hd,hd',hw'⟩ := hq'
  have hhalf : D*Q.q^(3*τ) ≤ 1/2 := (hs ⟨hq,hw'⟩).le
  have hh := ha Q hk hw hq hd
  rw [sub_sub_cancel] at hh
  have hf := hb Q.q hq hd' Q hk hw le_rfl
  have hv' : ∀ᶠ n in atTop, c/24 * Q.q^r ≤ |signedMass g Q| →
      |fourthGap Q n / mixedMass g Q - 1| ≤ B*|signedMass g Q|^τ := by
    by_cases hz : c/24 * Q.q^r ≤ |signedMass g Q|
    · filter_upwards [(hf hz).1.estimate] with n hn _
      exact hn
    exact Eventually.of_forall fun _ hu => False.elim (hz hu)
  filter_upwards [hh,hv'] with n hn ho
  intro x y hx hy s hc'
  have hp : 0 < |s| := lt_of_lt_of_le (by positivity) hc'
  have hm := measured_precision hk hq hc hA hx hy (show s = (x-y)/2 from rfl) hc' hn
  obtain ⟨hor,hz,hM,hb'⟩ := hg.signal_test hk hw hq hc hc' hhalf hm
  have hy' := hf hz
  have hb'' : B*|signedMass g Q|^τ ≤ B*25^τ*Q.q^(3*τ) :=
    (mul_le_mul_of_nonneg_left (hg.cubic_power hk hw hq ht) hB.le).trans_eq (by ring)
  refine ⟨hor,?_,hy'.orient hor ?_⟩
  · exact (relative_measured hp hy'.1.1 hM hb' (ho hz)).trans (by linarith only [hb''])
  linarith only [hb'',show 0 ≤ B*25^τ*Q.q^(3*τ) by positivity,
    show 0 ≤ D*Q.q^(3*τ) by positivity]

end Claim
end Kitaev
