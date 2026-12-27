module

public import Chiral.LimitsTest
public import Chiral.PairedMesh

/-!
# Common plane values of every original spin word for the simultaneous perturbation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Frequency Scale Thermal Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {M : Drive} {j k n : ℕ} {g t u c b ε : ℝ}
variable {R H : Obs L} {D F : Frame (Space L)}
open PlaneSpin WeakSpin Schedule
variable {Q : Input} {C q r τ a x y κ : ℝ} {l : List Letter}

def Ready (l : List Letter) (n : ℕ) (w : Reading Q) : Prop :=
  sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass ≤ w.t.side ∧
  SlowGap (Q.model.drive.path : SitePath w.t.side) Q.gap ∧
  Indist (band w.F) (w.t.center,false) (radius l) (tolerance n)

theorem ready_large (h : Chosen Q q c r τ)
    (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L)
    (l : List Letter) (n : ℕ) : ∀ᶠ w in readings Q, Ready l n w := by
  have hu : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun L : ℕ => Real.exp (-(Q.rate*L))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hu.const_mul_atTop (h.rate_pos hd))
  have hw : Tendsto (fun L : ℕ => Q.bound*Real.exp (-(Q.rate*L))) atTop (𝓝 0) := by
    simpa using hv.const_mul Q.bound
  have hs : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
      ∀ F, Diagonalizes (Q.H L) F → ∀ p, Indist (band F) (p,false) (radius l) (tolerance n) := by
    filter_upwards [hd,eventually_ge_atTop (sizeCut Q.model.drive.base Q.model.drive.mass),
      eventually_ge_atTop (32 * radius l),hw.eventually (gt_mem_nhds (tolerance_pos n))]
      with L hL ht hr hn
    intro inst hl F hF p
    exact ((h.estimates ht hl (hL hl) hF).2.2.1 (p,false)).mono (by omega) hn.le
  filter_upwards [(grows Q).eventually (eventually_ge_atTop
    (sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass)),(grows Q).eventually hd,
    (grows Q).eventually hs] with w hL ht hw
  exact ⟨hL,(ht w.even).1,hw w.even w.F w.diag w.t.center⟩

def Common (Q : Input) : Prop :=
  ∀ l : List Letter, ∃ z : ℂ, Tendsto (observe l) (readings Q) (𝓝 z)

theorem common (h : Chosen Q q c r τ)
    (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) : Common Q := by
  intro l
  apply pair_criterion (ready_large h hd l)
  intro w hw
  let d := duoOf w (fun n z => (hw n z).1)
  let B : Bases d := fun n z => (w n z).F
  let V : Items d := fun n z => (w n z).R
  have hg : 0 < Q.gap := mul_pos (by norm_num) h.ref_pos
  have hf (n z) : Diagonalizes (atTime Q.model.drive (d.t n z).side 1) (B n z) := by
    change Diagonalizes (put Q.model.drive.path (1 : Cell (d.t n z).side → ℝ)) (B n z)
    rw [Drive.one]
    exact h.norm_diag (d.big n z) (w n z).diag
  obtain ⟨S,ha,hv⟩ := origin_tests (M := Q.model.drive) d h.ref
    (fun n z => (w n z).even) (fun n z => (hw n z).2.1) (fun L _ => Q.reference L)
  exact mesh_compare (l := l) (V := V) hg (fun n z => (hw n z).2.2.1)
    hf (fun n z => (w n z).state) (fun n z => (hw n z).2.2.2) ha hv

end SpinLimit
end Kitaev
