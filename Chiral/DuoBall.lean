module

public import Chiral.DuoIntegral
public import Chiral.DuoRotation
public import Chiral.OuterFlow
public import Chiral.DuoStar

/-!
# Fixed neighborhoods of arbitrary centers on growing tori
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}

def radius : List Letter → ℕ
  | [] => 0
  | i::l => max (PlaneSpin.size i.1.1) (radius l)

theorem op_local (t : View) (l : List Letter) :
    Local (t.center,false) (radius l) (t.op l) := by
  induction l with
  | nil => exact fun _ _ _ => Commute.one_left _
  | cons i l ih =>
    change Local _ _ (σ (t.site i.1) i.2 * t.op l)
    exact (Local.single _ _ ((t.distance _).trans (le_max_left _ _))).mul
      (widen ih (le_max_right _ _))

def wordBill (l : List Letter) := 2 * ((radius l:ℝ)+2)^5

theorem word_watch (t : View) (l : List Letter) :
    Watches t.center 1 0 5 (t.op l) (wordBill l) := by
  intro q
  by_cases hd : radius l + 1 < rad t.center q
  · rw [probe_zero (op_local t l) hd,norm_zero,mul_zero]
    unfold wordBill
    positivity
  have he : weightAt t.center 1 0 5 q ≤ ((radius l:ℝ)+2)^5 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 1+(rad t.center q-0) ≤ radius l + 2 by omega)
  rw [mul_comm]
  have hh := (probe_norm q 1 (t.op l)).trans
    (mul_le_mul_of_nonneg_left (PlaneSpin.norm_word l t) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_one] at hh
  exact mul_le_mul hh he (weightAt_nn _ _ _ _ _) (by norm_num)

theorem cells_reindex (t : View) (ht : t.flip = false) (hl : 2*k < t.side)
    (f : Cell t.side → Obs t.side) :
    ∑ q ∈ Propagation.cells t.center k, f q = ∑ p ∈ box k, f (t.point p) := by
  symm
  simp only [View.point_eq,View.signed,ht,Bool.false_eq_true,ite_false]
  refine Finset.sum_bij (fun p _ => t.center + PlaneSpin.delta t.side p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hd := (mem_box p).mp hp
    rw [cells_mem,rad_delta hl t.center hd]
    exact hd
  · intro p hp q hq he
    have hh := congrArg (fun v => unwrap t.center v k) he
    rwa [unwrap_delta hl t.center ((mem_box _).mp hp),unwrap_delta hl t.center ((mem_box _).mp hq)] at hh
  intro v hv
  exact ⟨unwrap t.center v k,(mem_box _).mpr (unwrap_size (cells_mem.mp hv)),unwrap_back _ _ _⟩

abbrev Terms (d : Duo) := (n : ℕ) → (z : Bool) → Cell (d.t n z).side → Obs (d.t n z).side

def nearby (G : Terms d) (k : ℕ) : Items d :=
  fun n z => ∑ q ∈ Propagation.cells (d.t n z).center k, G n z q
def total (G : Terms d) : Items d := fun n z => ∑ q, G n z q

variable {G : Terms d}

def Compatible (G : Terms d) :=
  ∀ p, Matches (d := d) (fun n z => G n z ((d.t n z).point p))

def cap (k : ℕ) (b : ℝ) := (↑(4*(k+1)^2:ℕ):ℝ)*b

theorem cap_bound {F : Cell L → Obs L} (hb : ∀ q, ‖F q‖ ≤ b) (p : Cell L) (k : ℕ) :
    ‖∑ q ∈ Propagation.cells p k, F q‖ ≤ cap k b := by
  have h₀ := (norm_nonneg _).trans (hb p)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ b fun q _ => hb q).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cells_card _ _)) h₀

theorem Duo.large (d : Duo) (k : ℕ) : ∀ᶠ n in atTop, ∀ z, k < (d.t n z).side :=
  eventually_all.mpr fun z => (d.grows z).eventually (eventually_gt_atTop k)

theorem Compatible.near (h : Compatible G) (hb : ∀ n z q, ‖G n z q‖ ≤ b) (k : ℕ) :
    Matches (nearby G k) := by
  have h₀ := (norm_nonneg _).trans (hb 0 false 0)
  have hw := sum_point (s := box k) (A := fun p n z => G n z ((d.t n z).point p))
    (fun p _ => h p)
  refine hw.congr ⟨cap k b,by unfold cap; positivity,fun n z => cap_bound (hb n z) _ _⟩ ?_
  filter_upwards [d.large (2*k)] with n hn z
  exact cells_reindex _ (d.front n z) (hn z) _

end SpinLimit
end Kitaev
