module

public import Chiral.Nest
public import Chiral.Regions

/-!
# Cell windows for flux checks and one-particle rows
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q : Cell L} {g : Gauge L} {r s : ℕ}

def near (p q : Cell L) (r : ℕ) : ℝ := if rad p q ≤ r then 1 else 0

def area (r : ℕ) := 4*((r:ℝ)+1)^2

theorem area_pos (r : ℕ) : 0 < area r := by unfold area; positivity

theorem near_sum (q : Cell L) (r : ℕ) : ∑ p, near p q r ≤ area r := by
  have he : ∑ p, near p q r = ((Propagation.cells q r).card:ℝ) := by
    have hu : Propagation.cells q r = Finset.univ.filter (fun p => rad p q ≤ r) := by
      ext p
      simp [rad_symm p q]
    rw [hu,← Finset.sum_boole]; rfl
  rw [he,area]
  exact_mod_cast Propagation.cells_card q r

def pad (p : Cell L) (r : ℕ) : Op (Pin L) := rd (fun i => near p (Patch.cell i) r)

theorem pad_proj (p : Cell L) (r : ℕ) : IsStarProjection (pad p r) := by
  refine ⟨?_,rd_star _⟩
  change rd _ * rd _ = rd _
  rw [rd_mul]
  congr 1
  funext i
  dsimp [near]
  split <;> norm_num

theorem pad_sum (L : ℕ) [NeZero L] (r : ℕ) :
    ∑ p : Cell L, pad p r ≤ area r • (1 : Op (Pin L)) := by
  let u := fun i : Pin L => ∑ p, near p (Patch.cell i) r
  have he : ∑ p : Cell L, pad p r = rd u := by
    ext i j
    by_cases hij : i=j <;> simp [u,pad,rd,hij,Matrix.sum_apply]
  rw [he,← rd_const]
  exact rd_mono fun _ => near_sum _ _

def clear (p : Cell L) (r : ℕ) (g : Gauge L) :=
  ∀ q, rad p q ≤ r → mismatch q g = 0

omit [NeZero L] in
theorem clear_le (hh : clear p s g) (hr : r ≤ s) : clear p r g :=
  fun q hq => hh q (hq.trans hr)

def flaw (p : Cell L) (r : ℕ) (g : Gauge L) := ∑ q, near p q r * mismatch q g

omit [NeZero L] in
theorem mismatch_nn (q : Cell L) (g : Gauge L) : 0 ≤ mismatch q g := by
  unfold Paths.mismatch
  split <;> norm_num

theorem flaw_pos (p : Cell L) (r : ℕ) (g : Gauge L) : 0 ≤ flaw p r g := by
  apply Finset.sum_nonneg
  exact fun q _ => mul_nonneg (by unfold near; split <;> norm_num) (mismatch_nn _ _)

theorem dirty (hc : ¬ clear p r g) : 1 ≤ flaw p r g := by
  unfold clear at hc
  push Not at hc
  obtain ⟨q,hq,hg⟩ := hc
  have hm : mismatch q g = 1 := by
    unfold Paths.mismatch at hg ⊢
    split at hg <;> simp_all
  apply le_trans _ (Finset.single_le_sum (f := fun u => near p u r * mismatch u g)
    (fun u _ => mul_nonneg (by unfold near; split <;> norm_num) (mismatch_nn _ _)) (Finset.mem_univ q))
  simp [near,hq,hm]

theorem flaw_sum (g : Gauge L) (r : ℕ) :
    ∑ p, flaw p r g ≤ area r * nflux g := by
  have he : ∑ q, mismatch q g = (nflux g:ℝ) :=
    Patch.bad_sum (fun i => g (i,false)) (fun i => g (i,true))
  unfold flaw
  rw [Finset.sum_comm,← he,Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (near_sum q r) (mismatch_nn q g)

theorem test_sum (F : Op (Pin L)) (r : ℕ) :
    ∑ p, test F (pad p r) ≤ area r • (F * star F) := by
  have he := dress_mono F (pad_sum L r)
  simp only [test,dress,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one] at he ⊢
  exact he

end Shell
end Kitaev
