module

public import Chiral.SpinString

/-!
# Enumerating the three distinct nonperiodic spin vacua
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}

open Schedule
variable {S : Gauge L → Obs L}

theorem three_indices (hs : ∀ g, Slice g x y κ (S g)) (hL : 2 ≤ L) (hl : Even L) :
    ∃ e : Fin 3 → Gauge L, Function.Injective e ∧ (∀ i, S (e i) ≠ 0) ∧
      ∑ i, S (e i) = ∑ g, S g := by
  classical
  let T := Finset.univ.filter fun g => S g ≠ 0
  have hm (g : Gauge L) : g ∈ T ↔ S g ≠ 0 := by simp [T]
  have hc : T.card = 3 := by
    rw [← slice_weight hs hL hl,← Finset.sum_filter_of_ne (p := fun g => S g ≠ 0)]
    · change T.card = ∑ g ∈ T, (S g).rank
      rw [Finset.sum_congr rfl (fun g hg => (hs g).rank_one hL hl ((hm g).mp hg))]
      simp
    intro g _ hn h
    exact hn (by simp [h])
  have hd : Fintype.card T = 3 := by simpa using hc
  let e := (Fintype.equivFinOfCardEq hd).symm
  refine ⟨fun i => (e i).1,fun i j h => e.injective (Subtype.ext h),
    fun i => (hm _).mp (e i).2,?_⟩
  calc
    _ = ∑ g ∈ T, S g := by
      refine Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2)
        (fun i _ j _ h => e.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
      intro g hg
      refine ⟨e.symm ⟨g,hg⟩,Finset.mem_univ _,?_⟩
      rw [e.apply_symm_apply]
    _ = _ := by
      simp only [T,Finset.sum_filter]
      exact Finset.sum_congr rfl (fun g _ => by by_cases hg : S g = 0 <;> simp [hg])

theorem three_vacua (hm : NearModel x y κ) (hl : Even L)
    (hL : sizeCut (exchange x y) κ ≤ L) (hD : Diagonalizes (exactH L x y κ) D) :
    ∃ (e : Fin 3 → Gauge L) (V : Fin 3 → Obs L), Function.Injective e ∧
      (∀ i, Slice (e i) x y κ (V i) ∧ V i ≠ 0) ∧
      (∀ i j, i ≠ j → V i * V j = 0) ∧ ∑ i, V i = band D := by
  have ha : spinHigh (exchange x y) κ L < spinLow (exchange x y) κ L + spinMass (exchange x y) κ := by
    linarith only [width_eq (exchange x y) κ L,width_gap hm.regime hL,(size_rate hm.regime).2]
  simp [spinHigh,spinLow,spinMass,exchange] at ha
  have hs := size_ge hL
  have ht : 2^246 ≤ L := threshold_size hL
  choose S hS using sector_slice ht hl hm.hx hm.hy hm.mass hm.small
  have hw : Physical.Window (exactH L x y κ) (∑ g, S g) (low L x y κ) (high L x y κ) (bulkGap x y κ) :=
    ⟨spinH_hermitian hs _ _ _ _,slices_project hS,slices_rank hs hl hS,
      slices_comm hs hS,slices_lower hS,slices_upper hS⟩
  obtain ⟨e,he,hn,heq⟩ := three_indices hS hs hl
  exact ⟨e,S ∘ e,he,fun i => ⟨hS _,hn i⟩,
    fun _ _ h => slices_orthogonal hS (he.ne h),heq.trans (hw.band_eq (size_dim hL) ha hD).symm⟩

end Effective
end Kitaev
