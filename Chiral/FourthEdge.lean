module

public import Chiral.Identification

/-!
# The upper accumulation point of the microscopic fourth gap
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {M e a F b c u : ℝ}

/-- Limsup through all positive even sizes, in physical energy units. -/
def upperGap (Q : Input) := Filter.limsup (fourthGap Q) atTop

theorem FiniteBand.fourth (h : FiniteBand Q M e) :
    ∀ᶠ n in atTop, M/2 ≤ fourthGap Q n ∧
      (1-e)*M ≤ fourthGap Q n ∧ fourthGap Q n ≤ (1+e)*M := by
  have hM := h.1
  obtain ⟨_,a,F,_,_,hs⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop N] with n hn
  have : NeZero (n+1+(n+1)) := ⟨by omega⟩
  have hg : M/2 ≤ fourthGap Q n ∧ |fourthGap Q n / M - 1| ≤ e :=
    (hN (n+1+(n+1)) (by omega) ⟨n+1,rfl⟩).2
  obtain ⟨hl,hu⟩ := abs_le.mp hg.2
  exact ⟨hg.1,(le_div_iff₀ hM).mp (by linarith only [hl]),
    (div_le_iff₀ hM).mp (by linarith only [hu])⟩

theorem FiniteBand.subsequence (h : FiniteBand Q M e) :
    ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
      Tendsto (fun n => fourthGap Q (l n)) atTop (𝓝 (upperGap Q)) := by
  have hu := isBoundedUnder_of_eventually_le (h.fourth.mono fun _ hn => hn.2.2)
  have hl := isBoundedUnder_of_eventually_ge (h.fourth.mono fun _ hn => hn.1)
  obtain ⟨l,ht,hg⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hu
  exact ⟨l,hg,ht⟩

theorem FiniteBand.upper (h : FiniteBand Q M e) :
    M/2 ≤ upperGap Q ∧ (1-e)*M ≤ upperGap Q ∧ upperGap Q ≤ (1+e)*M := by
  obtain ⟨l,hl,hg⟩ := h.subsequence
  have hh := hl.eventually h.fourth
  exact ⟨ge_of_tendsto hg (hh.mono fun _ hn => hn.1),
    ge_of_tendsto hg (hh.mono fun _ hn => hn.2.1),
    le_of_tendsto hg (hh.mono fun _ hn => hn.2.2)⟩

theorem FiniteBand.upper_pos (h : FiniteBand Q M e) : 0 < upperGap Q :=
  (half_pos h.1).trans_le h.upper.1

theorem FiniteBand.upper_error (h : FiniteBand Q M e) :
    |upperGap Q/M-1| ≤ e := by
  obtain ⟨hl,hu⟩ := h.upper.2
  exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ h.1).mpr hl],
    by linarith only [(div_le_iff₀ h.1).mpr hu]⟩

end Claim
end Kitaev
