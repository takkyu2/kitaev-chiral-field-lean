module

public import Chiral.Disjoint

/-!
# One common cofinal choice for all bounded local spin observations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

/-- A cofinal family of even tori, in the physical endpoint band. -/
structure Tower (Q : Input) where
  sample : ℕ → Reading Q
  root : ∀ n, (sample n).t.center = 0
  grows : Tendsto (fun n => (sample n).t.side) atTop atTop

variable {Q : Input}
abbrev Tower.view (T : Tower Q) (n : ℕ) := (T.sample n).t
abbrev Tower.L (T : Tower Q) (n : ℕ) := (T.view n).side
abbrev Stream (T : Tower Q) := (n : ℕ) → Obs (T.L n)

def cofinal : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
theorem cofinal_le : cofinal ≤ atTop := Ultrafilter.of_le _
instance : cofinal.NeBot := (Ultrafilter.of (atTop : Filter ℕ)).neBot

theorem select_scalar (c : ℕ → ℂ) (b : ℝ) (hb : ∀ᶠ n in cofinal, ‖c n‖ ≤ b) :
    ∃ z : ℂ, Tendsto c cofinal (𝓝 z) := by
  have hu : (↑((Ultrafilter.of (atTop : Filter ℕ)).map c) : Filter ℂ) ≤
      Filter.principal (Metric.closedBall 0 b) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    change ∀ᶠ n in cofinal, c n ∈ Metric.closedBall 0 b
    simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) b).ultrafilter_le_nhds _ hu
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z,hz⟩

variable {T : Tower Q} {A B : Stream T} {X Y : Expr}

abbrev Fixed {T : Tower Q} (A : Stream T) (X : Expr) :=
  Tendsto (fun n => ‖A n - X.eval (T.view n)‖) cofinal (𝓝 0)

theorem Fixed.const {z : ℂ} {c : ℕ → ℂ}
    (hc : Tendsto c cofinal (𝓝 z)) (he : ∀ᶠ n in cofinal, A n = c n • 1) :
    Fixed A (.scale z .one) := by
  apply (tendsto_iff_norm_sub_tendsto_zero.mp hc).congr'
  filter_upwards [he] with n hn
  simp only [hn,Expr.eval,← sub_smul,norm_smul,norm_one,mul_one]

theorem Fixed.add (h : Fixed A X) (k : Fixed B Y) : Fixed (fun n => A n+B n) (.add X Y) := by
  have hv := Tendsto.add h k
  rw [add_zero] at hv
  apply squeeze_zero (fun _ => norm_nonneg _) _ hv
  intro n
  rw [Expr.eval,add_sub_add_comm]
  exact norm_add_le _ _

theorem Fixed.scale (h : Fixed A X) (z : ℂ) : Fixed (fun n => z • A n) (.scale z X) := by
  have hv := Tendsto.const_mul ‖z‖ h
  rw [mul_zero] at hv
  apply hv.congr
  intro n
  rw [Expr.eval,← smul_sub,norm_smul]

theorem Fixed.atom (h : Fixed A X) (j : Letter) :
    Fixed (fun n => (T.view n).atom j * A n) (.mul (.atom j) X) := by
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro n
  rw [Expr.eval,Expr.eval,← mul_sub]
  apply (norm_mul_le _ _).trans
  simp [View.atom]

end BulkCAR
end Kitaev
