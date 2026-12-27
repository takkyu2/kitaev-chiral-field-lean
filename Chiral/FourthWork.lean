module

public import Chiral.FourthReadings
public import Chiral.PlaneEnergy

/-!
# The plane variance inequality with the limsup of actual finite gaps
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

open SpinLimit Excitation Paths

def readingGap (w : Reading Q) := E (Q.H w.t.side) 4 - E (Q.H w.t.side) 3

/-- The gap in the variance estimate can be the observed fourth gap.
The exponentially small loss stays uniform whenever that gap is bounded. -/
theorem FiniteBand.loss_at (h : FiniteBand Q M e) (u : ℝ) {ε : ℝ} (he : 0 < ε)
    (X : Expr) :
    ∀ᶠ w in readings Q, readingGap w ≤ u →
      readingGap w * variance w.R (X.eval w.t) ≤ work (Q.H w.t.side) w.R (X.eval w.t)
        + ε * ‖X.eval w.t‖^2 := by
  obtain ⟨hm,a,C,ha,_,hh⟩ := h
  filter_upwards [(grows Q).eventually hh,(grows Q).eventually
    ((decay ha Q.energy u C).eventually (ge_mem_nhds he)),
    (grows Q).eventually (eventually_ge_atTop (32*X.span))] with w hw hε hL
  intro hg
  obtain ⟨⟨hH,hd,hb,_,hs⟩,hi,_⟩ := hw w.even
  obtain ⟨z,hz⟩ := (hs w.F w.diag).2.2.2.1 (w.t.center,false) (X.eval w.t)
    (Propagation.widen (X.supported w.t) (by omega))
  refine (finite hH w.diag hd w.state ((half_pos hm).le.trans hi) le_rfl hb hz).trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hg (sq_nonneg _)) _).trans hε

theorem FiniteBand.local_work (h : FiniteBand Q M e) (hc : Common Q) (X : Expr) :
    upperGap Q * varianceAt Q X ≤ workAt Q X := by
  obtain ⟨w,hw,ht⟩ := h.top_readings
  change Tendsto (fun n => readingGap (w n)) atTop (𝓝 (upperGap Q)) at ht
  apply le_of_forall_pos_le_add
  intro ε he
  let d := ε/(X.weight^2+1)
  have hh : 0 < d := by unfold d; positivity
  apply le_of_tendsto_of_tendsto (ht.mul ((hc.variance X).comp hw))
    (((hc.work X).comp hw).add_const ε)
  filter_upwards [hw.eventually (h.loss_at (upperGap Q + 1) hh X),
    ht.eventually (ge_mem_nhds (lt_add_one (upperGap Q)))] with n hn hg
  apply (hn hg).trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (X.budget (w n).t) 2)
    hh.le).trans
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh.le).trans_eq
    (div_mul_cancel₀ ε (by positivity))

end Claim
end Kitaev
