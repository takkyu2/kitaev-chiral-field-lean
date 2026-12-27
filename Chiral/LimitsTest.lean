module

public import Chiral.RootedTests
public import Chiral.MeshRead

/-!
# Reduction of a common plane limit to comparisons at two arbitrary volumes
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

instance reading_ne (Q : Input) : (readings Q).NeBot := by
  rw [readings,comap_neBot_iff_frequently,frequently_atTop]
  intro n
  let L := 2*(n+1)
  have hL : 2 ≤ L := by unfold L; omega
  let : NeZero L := ⟨by omega⟩
  obtain ⟨F,hf⟩ := eigenbasis_exists (Q.herm hL)
  obtain ⟨R,hr⟩ := band_nonempty F
  exact ⟨L,by unfold L; omega,⟨⟨L,0,false⟩,rfl,hL,even_two_mul _,F,R,hf,hr⟩,rfl⟩

theorem grows (Q : Input) :
    Tendsto (fun w : Reading Q => w.t.side) (readings Q) atTop := tendsto_comap

def observe (l : List Letter) (w : Reading Q) := mean w.R (w.t.op l)

theorem pair_criterion {f : Reading Q → ℂ} {p : ℕ → Reading Q → Prop}
    (hp : ∀ n, ∀ᶠ w in readings Q, p n w)
    (hs : ∀ w : ℕ → Bool → Reading Q, (∀ n z, n ≤ (w n z).t.side ∧ p n (w n z)) →
      Tendsto (fun n => f (w n false) - f (w n true)) atTop (𝓝 0)) :
    ∃ x, Tendsto f (readings Q) (𝓝 x) := by
  classical
  apply CompleteSpace.complete
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  by_contra h
  have hm (n : ℕ) : ∃ u : Bool → Reading Q, (∀ z, n ≤ (u z).t.side ∧ p n (u z)) ∧
      ε ≤ dist (f (u false)) (f (u true)) := by
    let T := {w : Reading Q | n ≤ w.t.side ∧ p n w}
    have hT : T ∈ readings Q := ((grows Q).eventually (eventually_ge_atTop n)).and (hp n)
    by_contra! hn
    apply h
    refine ⟨f '' T,show ∀ᶠ w in readings Q, f w ∈ f '' T from
      (show ∀ᶠ w in readings Q, w ∈ T from hT).mono (fun w hw => ⟨w,hw,rfl⟩),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hn (fun z => if z then y else x) (by intro z; cases z; exact hx; exact hy)
  choose w hw hu using hm
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (hs w hw) ε he).exists
  rw [dist_zero_right,← dist_eq_norm] at hn
  exact (hu n).not_gt hn

def duoOf (w : ℕ → Bool → Reading Q) (hw : ∀ n z, n ≤ (w n z).t.side) : Duo where
  t n z := (w n z).t
  front n z := (w n z).front
  big n z := (w n z).big
  grows z := tendsto_atTop_mono (fun n => hw n z) tendsto_id

end SpinLimit
end Kitaev
