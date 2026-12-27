module

public import Chiral.DriveMesh
public import Chiral.RootLimit

/-!
# Common local tests from the actual three physical vacuum states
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

def origin (M : Drive) (L : ℕ) [NeZero L] := low3 (atTime M L 0)

theorem vacuum_choice (hm : NearModel x y κ) (hl : Even L)
    (hL : sizeCut (exchange x y) κ ≤ L)
    (he : atTime M L 0 = exactH L x y κ) :
    ∃ (R : Obs L) (f : Gauge L), Slice f x y κ R ∧ R ≠ 0 ∧ origin M L * R = R := by
  have ht := atTime_herm M (size_ge hL) (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  obtain ⟨B,hB,hb⟩ := low3_spec ht
  rw [he] at hB
  obtain ⟨e,V,_,hs,hn,hv⟩ := Effective.three_vacua hm hl hL hB
  refine ⟨V 0,e 0,(hs 0).1,(hs 0).2,?_⟩
  rw [origin,hb,← hv,Finset.sum_mul,Finset.sum_eq_single 0]
  · exact (hs 0).1.proj.isIdempotentElem.eq
  · exact fun i _ h => hn i 0 h
  simp

def trials (S : Items d) : Tests d := fun n z =>
  { toFun := mean (S n z)
    map_add' := mean_add _
    map_smul' := fun _w _X => mean_smul _ _ _ }

theorem trials_agree (hm : NearModel x y κ) (hl : ∀ n z, Even (d.t n z).side)
    (hs : ∀ n z, ∃ f, Slice f x y κ (S n z) ∧ S n z ≠ 0) :
    Agrees (trials S) ∧ ∀ n z, State (S n z) := by
  choose f hf hn using hs
  let w (n : ℕ) (z : Bool) : Rooted x y κ :=
    ⟨d.t n z,d.front n z,d.big n z,hl n z,f n z,S n z,hf n z,hn n z⟩
  refine ⟨⟨⟨1,zero_le_one,fun n z X => (norm_mean_le (w n z).state _).trans_eq (one_mul _).symm⟩,?_⟩,
    fun n z => (w n z).state⟩
  intro l
  obtain ⟨c,hc⟩ := fixed_limit hm l
  have ht (z : Bool) : Tendsto (fun n => w n z) atTop (sheetLimit x y κ) := by
    rw [sheetLimit,large,Filter.comap_comap]
    exact tendsto_comap_iff.mpr (d.grows z)
  have he := (hc.comp (ht false)).sub (hc.comp (ht true))
  rw [sub_self] at he
  exact he

theorem origin_tests (d : Duo) (hm : NearModel x y κ) (hl : ∀ n z, Even (d.t n z).side)
    (hL : ∀ n z, sizeCut (exchange x y) κ ≤ (d.t n z).side)
    (he : ∀ L : ℕ, ∀ [NeZero L], atTime M L 0 = exactH L x y κ) :
    ∃ S : Items d, Agrees (trials S) ∧ ∀ n z,
      State (S n z) ∧ origin M (d.t n z).side * S n z = S n z := by
  choose S f hf hn hu using fun n z => vacuum_choice hm (hl n z) (hL n z) (he _)
  have hh := trials_agree (S := S) hm hl (fun n z => ⟨f n z,hf n z,hn n z⟩)
  exact ⟨S,hh.1,fun n z => ⟨hh.2 n z,hu n z⟩⟩

end SpinLimit
end Kitaev
