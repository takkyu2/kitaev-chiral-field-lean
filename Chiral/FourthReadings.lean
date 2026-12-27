module

public import Chiral.PhysicalLimit
public import Chiral.FourthEdge

/-!
# Cofinal physical spin states attaining the upper gap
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

open SpinLimit PlaneSpin

/-- Pick a reading at each even side, using an actual spin eigenbasis
and a positive trace-one state in its lowest three levels. -/
theorem sampled_sides (Q : Input) :
    ∃ w : ℕ → Reading Q, Tendsto w atTop (readings Q) ∧ ∀ n,
      E (Q.H (w n).t.side) 4 - E (Q.H (w n).t.side) 3 = fourthGap Q n := by
  have choose (n : ℕ) : ∃ w : Reading Q, w.t.side = n+1+(n+1) ∧
      E (Q.H w.t.side) 4 - E (Q.H w.t.side) 3 = fourthGap Q n := by
    let L := n+1+(n+1)
    have hL : 2 ≤ L := by unfold L; omega
    let : NeZero L := ⟨by omega⟩
    obtain ⟨D,hd⟩ := eigenbasis_exists (Q.herm hL)
    obtain ⟨R,hr⟩ := band_nonempty D
    exact ⟨⟨⟨L,0,false⟩,rfl,hL,⟨n+1,rfl⟩,D,R,hd,hr⟩,rfl,rfl⟩
  choose w hw using choose
  refine ⟨w,?_,fun n => (hw n).2⟩
  rw [readings,tendsto_comap_iff]
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  change m ≤ (w n).t.side
  rw [(hw n).1]
  omega

theorem FiniteBand.top_readings (h : FiniteBand Q M e) :
    ∃ w : ℕ → Reading Q, Tendsto w atTop (readings Q) ∧
      Tendsto (fun n => E (Q.H (w n).t.side) 4 - E (Q.H (w n).t.side) 3)
        atTop (𝓝 (upperGap Q)) := by
  obtain ⟨l,hl,hg⟩ := h.subsequence
  obtain ⟨w,hw,he⟩ := sampled_sides Q
  exact ⟨w ∘ l,hw.comp hl,hg.congr fun n => (he (l n)).symm⟩

theorem Plane.common (h : Plane Q M) : SpinLimit.Common Q := by
  obtain ⟨E,hn,hi,hc,π,Ω,H,hπ,-⟩ := h
  intro l
  have rep : ∃ X : Expr, ∀ t : View, X.eval t = t.op l := by
    induction l with
    | nil => exact ⟨.one, fun _ => rfl⟩
    | cons i l ih =>
      obtain ⟨X,hX⟩ := ih
      exact ⟨.mul (.atom i) X,fun t => by rw [Expr.eval,hX]; rfl⟩
  obtain ⟨X,hX⟩ := rep
  exact ⟨_,(hπ.2.2.1 X).congr fun w => by rw [meas,observe,hX]⟩

end Claim
end Kitaev
