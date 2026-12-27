module

public import Chiral.ShellSlice

/-!
# Combined flux and high-mode cost in the full spin system
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Bloch Patch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ}
variable {r s : ℕ → ℕ} {F : ℕ → Op (Pin L)} {w : ℕ → ℝ}
variable {P : Cell L → Obs L} {j : ℕ}

def origin (L : ℕ) [NeZero L] (x y κ : ℝ) := refEnergy L x y κ - slack L
def shifted (L : ℕ) [NeZero L] (x y κ : ℝ) :=
  exactH L x y κ - origin L x y κ • (1:Obs L)

theorem sector_spending (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y) (hm : |κ| ≤ maxMass 80)
    (h : Cover (matrix g x y κ) F r w)
    (hh : ∀ p, SliceTest g p (s j) (chosen F r p j) (P p))
    (hb : area (s j) ≤ 8*w j*(2*barrier)) :
    ∑ p, (sector g - P p) ≤ (8*w j) • (shifted L x y κ * sector g) := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hz := sector_proj g
  have hv := compress_mono (h.matter j) (sector_herm g)
  rw [← map_sum,restrict_eq hz (form_sector _ _),map_sum,Matrix.mul_smul,Matrix.smul_mul,
    mul_sub,sub_mul,restrict_eq hz (form_sector _ _),form_exact hs,compress_scalar hz] at hv
  have hn : 0 ≤ 8*w j := by have := h.positive j; positivity
  have hf := flux_sector_penalty hL hx hy hm g
  have hd : ∑ p, flaw p (s j) g ≤ 8*w j * (loopEnergy g x y κ - origin L x y κ) := by
    apply (flaw_sum _ _).trans
    apply (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (nflux g))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hf) hn
  apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => (hh p).bound)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_smul,← Finset.sum_mul]
  apply (add_le_add (smul_le_smul_of_nonneg_right hd hz.nonneg) hv).trans_eq
  rw [mul_smul,← smul_add,sub_smul,shifted,sub_mul,Matrix.smul_mul,one_mul]
  unfold loopEnergy
  congr 1
  abel

theorem shifted_nn (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y) (hm : |κ| ≤ maxMass 80) :
    0 ≤ shifted L x y κ := by
  rw [shifted,sub_nonneg]
  exact (le_add_of_nonneg_right (smul_nonneg (by linarith [barrier_pos] : 0 ≤ 2*barrier)
    (F_nonneg L))).trans (flux_penalty hL hx hy hm)

structure Nested {d : Type} [Fintype d] [DecidableEq d] (Q : ℕ → Op d) : Prop where
  proj : ∀ j, IsStarProjection (Q j)
  inc : ∀ j, Q (j+1) * Q j = Q j

variable {D : Gauge L → ℕ → Op (Pin L)} {B : Gauge L → ℕ → Obs L} {p : Cell L}

theorem sum_nested (hd : ∀ g j, 0 ≤ D g j) (hi : ∀ g j, D g j ≤ D g (j+1))
    (hs : Monotone s) (hb : ∀ g j, SliceTest g p (s j) (D g j) (B g j)) :
    Nested (fun j => 1-∑ g, B g j) := by
  have he (i j : ℕ) (hij : ∀ g, D g i ≤ D g j) (hl : i ≤ j) :
      (∑ g, B g i) * (∑ g, B g j) = ∑ g, B g j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum,Finset.sum_eq_single g]
    · exact (hb g i).larger (hb g j) (hs hl) (hd _ _) (hij _)
    · exact fun g' _ hne => (hb g i).other (hb g' j) hne.symm
    simp
  have hP (j : ℕ) : IsStarProjection (∑ g, B g j) :=
    ⟨he j j (fun _ => le_rfl) le_rfl,by
      change star _ = _
      rw [star_sum]
      exact Finset.sum_congr rfl fun g _ => (hb g j).proj.isSelfAdjoint⟩
  refine ⟨fun j => (hP j).one_sub,fun j => ?_⟩
  have hh := congrArg star (he j (j+1) (fun g => hi g j) (Nat.le_succ _))
  rw [star_mul,(hP _).isSelfAdjoint.star_eq,(hP _).isSelfAdjoint.star_eq] at hh
  rw [sub_mul,one_mul,mul_sub,mul_one,hh,sub_self,sub_zero]

/-- Local tests are allowed to differ between centres. No commutation
between projections at distinct centres is imposed. -/
structure Family (F : Gauge L → ℕ → Op (Pin L)) (r s : ℕ → ℕ)
    (P : Gauge L → Cell L → ℕ → Obs L) : Prop where
  slice : ∀ g p j, SliceTest g p (s j) (chosen (F g) r p j) (P g p j)

def alarm (P : Gauge L → Cell L → ℕ → Obs L) (p : Cell L) (j : ℕ) := 1-∑ g, P g p j

theorem detectors (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y) (hm : |κ| ≤ maxMass 80)
    (h : ∀ g : Gauge L, Cover (matrix g x y κ) (D g) r w)
    (hs : Monotone s) (hb : ∀ j, area (s j) ≤ 8*w j*(2*barrier)) :
    ∃ P, Family D r s P ∧ (∀ p, Nested (alarm P p)) ∧
      ∀ j, ∑ p, alarm P p j ≤ (8*w j) • shifted L x y κ := by
  choose V hv using fun (g : Gauge L) (p : Cell L) (j : ℕ) =>
    slice_test ((h g).proj p j).nonneg ((h g).empty p j) g p (s j)
  refine ⟨V,⟨hv⟩,fun p => sum_nested (D := fun g j => chosen (D g) r p j)
    (B := fun g j => V g p j) (fun g j => ((h g).proj p j).nonneg)
    (fun g j => (h g).larger p j) hs (fun g j => hv g p j),fun j => ?_⟩
  have he := Finset.sum_le_sum (s := Finset.univ) (fun g _ =>
    sector_spending hL hx hy hm (h g) (fun p => hv g p j) (hb j))
  rw [Finset.sum_comm,← Finset.smul_sum,← Finset.mul_sum,
    show ∑ g : Gauge L, sector g = 1 from (loop_checks _).joint_sum,mul_one] at he
  simp only [Finset.sum_sub_distrib,show ∑ g : Gauge L, sector g = 1 from
    (loop_checks _).joint_sum] at he
  simpa only [alarm,Finset.sum_sub_distrib] using he

end Shell
end Kitaev
