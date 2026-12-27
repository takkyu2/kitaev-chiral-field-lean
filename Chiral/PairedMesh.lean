module

public import Chiral.RootedTests
public import Chiral.MeshRead

/-!
# Simultaneous control of the transported reference state on both volumes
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
open Majorana Swap Schedule PlaneSpin
variable {x y κ : ℝ} {d : Duo} {S : Items d}
variable {B : Bases d} {V : Items d} {l : List Letter}

def tolerance (n : ℕ) := 1/((n:ℝ)+1)
theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity
theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem simultaneous (hg : 0 < g)
    (hs : ∀ n z, SlowGap (M.path : SitePath (d.t n z).side) g)
    (hd : ∀ n z, Diagonalizes (atTime M (d.t n z).side 1) (B n z)) :
    ∃ N : ℕ → ℕ, (∀ n, 0 < N n) ∧ Tendsto N atTop atTop ∧
      ∀ n z, ‖band (B n z) - dress (convoy M g (N n) (d.t n z).side)
        (origin M (d.t n z).side)‖ ≤ tolerance n := by
  have hu (n : ℕ) (z : Bool) :
      ∀ᶠ k : ℕ in atTop, ‖band (B n z) - dress (convoy M g k (d.t n z).side)
        (origin M (d.t n z).side)‖ ≤ tolerance n := by
    have ht := atTime_herm M (d.big n z) (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    have hc : g ≤ E (atTime M (d.t n z).side 1) 4 - E (atTime M (d.t n z).side 1) 3 :=
      hs n z _ (uniform_slow _ ⟨zero_le_one,le_rfl⟩)
    rw [← low3_eq ht (hd n z) (by linarith)]
    exact mesh_fine (d.big n z) hg (hs n z) (tolerance_pos n)
  choose N hN he using fun n => ((eventually_gt_atTop n).and (eventually_all.mpr (hu n))).exists
  exact ⟨N,fun n => Nat.zero_lt_of_lt (hN n),
    tendsto_atTop_mono (fun n => (hN n).le) tendsto_id,he⟩

theorem mesh_compare (hg : 0 < g)
    (hs : ∀ n z, SlowGap (M.path : SitePath (d.t n z).side) g)
    (hd : ∀ n z, Diagonalizes (atTime M (d.t n z).side 1) (B n z))
    (hr : ∀ n z, InBand (B n z) (V n z))
    (hi : ∀ n z, Indist (band (B n z)) ((d.t n z).center,false) (radius l) (tolerance n))
    (ha : Agrees (trials S)) (hv : ∀ n z, State (S n z) ∧
      origin M (d.t n z).side * S n z = S n z) :
    Tendsto (deltaTest (trials V) (letters d l)) atTop (𝓝 0) := by
  obtain ⟨N,hn,ht,he⟩ := simultaneous hg hs hd
  have hh := drive_mesh d M hg hn ht
  let X : Items d := fun n z => dress (star (stages (meshTerms d M g N) N n z)) ((d.t n z).op l)
  let E (n : ℕ) (z : Bool) := mean (V n z) ((d.t n z).op l) - mean (S n z) (X n z)
  have hb (z) : Tendsto (fun n => E n z) atTop (𝓝 0) := by
    have hu (n : ℕ) : ‖E n z‖ ≤ 6*tolerance n := by
      have hp : IsStarProjection (origin M (d.t n z).side) := by
        rw [origin,(base_spec (atTime_herm M (d.big n z) ⟨le_rfl,zero_le_one⟩)).2]
        exact band_proj _
      apply (pull_mean (hh.unit n z) hp (hv n z).1 (hv n z).2 (hr n z) (he n z)
        (hi n z) (op_local _ _)).trans
      have := tolerance_pos n
      exact (mul_le_of_le_one_right (by positivity) (PlaneSpin.norm_word l _)).trans_eq (by ring)
    apply squeeze_zero_norm hu
    simpa using tolerance_zero.const_mul 6
  have hu : Tendsto (deltaTest (trials S) X) atTop (𝓝 0) := (hh.pull l).test ha
  have ht' := ((hb false).sub (hb true)).add hu
  rw [sub_zero,add_zero] at ht'
  apply ht'.congr
  intro n
  change E n false - E n true + (mean (S n false) (X n false) - mean (S n true) (X n true)) =
    mean (V n false) ((d.t n false).op l) - mean (V n true) ((d.t n true).op l)
  unfold E
  abel

end SpinLimit
end Kitaev
