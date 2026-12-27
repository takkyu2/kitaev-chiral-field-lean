module

public import Chiral.WatchMove

/-!
# A common polynomial cone for compositions and subdivisions of time
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {T S : Obs L → Obs L} {d e g z : ℝ}

structure Reach (T : Obs L → Obs L) (n : ℕ) (d : ℝ) : Prop where
  iso : ∀ X Y, ‖T X - T Y‖ = ‖X-Y‖
  norm : ∀ X, ‖T X‖ = ‖X‖
  tail : ∀ {p : Cell L} {s r : ℕ} {X : Obs L}, Local (p,false) s X → s ≤ r →
    ‖loss (p,false) r (T X)‖ * width s r ^ n ≤ 2*‖X‖*((r:ℝ)+1)^8*d^n

def Timed (A : Obs L) (n : ℕ) (d e : ℝ) : Prop :=
  ∀ t, e*|t| ≤ 1 → Reach (evolve A t) n d

theorem Reach.mono (h : Reach T n d) (hd : 0 ≤ d) (hv : d ≤ v) : Reach T n v :=
  ⟨h.iso,h.norm,fun hx hr => (h.tail hx hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hd hv n) (by positivity))⟩

theorem inside (X : Obs L) (p : Cell L) (s r n : ℕ) (hh : width s r ≤ d) :
    ‖loss (p,false) r X‖ * width s r ^ n ≤ 2*‖X‖*((r:ℝ)+1)^8*d^n := by
  have hw := width_pos s r
  apply mul_le_mul _ (pow_le_pow_left₀ hw.le hh _) (by positivity) (by positivity)
  exact (loss_le _ _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

def watchPrice (n : ℕ) := 2*2^(n+4)*Real.exp (rowPrice (n+4))*powerBill

theorem Reach.from_watch (hn : 1 ≤ n) (hB : 0 < B) (hc : 1 ≤ c) (hh : watchPrice n ≤ c)
    (hu : ∀ X Y, ‖T X - T Y‖ = ‖X-Y‖) (ht : ∀ X, ‖T X‖ = ‖X‖)
    (hw : ∀ {p : Cell L} {s : ℕ} {X : Obs L}, Local (p,false) s X →
      Watches p B s (n+4) (T X) (2*‖X‖*(2*(B:ℝ))^(n+4)*Real.exp (rowPrice (n+4)))) :
    Reach T n (c*B) := by
  refine ⟨hu,ht,?_⟩
  intro p s r X hl hr
  rcases le_total (width s r) (c*B) with he|he
  · simpa only [ht] using inside (T X) p s r n he
  have hb : (B:ℝ) ≤ (r:ℝ)+1 :=
    (le_mul_of_one_le_left (by positivity) hc).trans (he.trans
      (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le r s)) _))
  have hv : watchPrice n ≤ c^n := hh.trans (le_self_pow₀ hc (by omega))
  have h0 := powerBill_nn
  apply ((hw hl).tail hB hr).trans
  calc
    _ = 2*‖X‖*((r:ℝ)+1)^4*B^n * watchPrice n * B^4 := by
      rw [watchPrice,mul_pow,pow_add (B:ℝ)]; ring
    _ ≤ 2*‖X‖*((r:ℝ)+1)^4*B^n * c^n * ((r:ℝ)+1)^4 := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

theorem Watches.mono (h : Watches p B s n X a) (ha : a ≤ b) : Watches p B s n X b :=
  fun q => (h q).trans ha

theorem Reach.dress_iso {U : Obs L} (hu : U ∈ unitary (Obs L)) (X Y : Obs L) :
    ‖dress U X - dress U Y‖ = ‖X-Y‖ := by rw [← dress_sub,norm_dress hu]

theorem Reach.motion {U G : ℝ → Obs L} (hu : Motion U G)
    (hn : 1 ≤ n) (hB : 0 < B) (hc : 1 ≤ c) (hh : watchPrice n ≤ c)
    (hg : ∀ u, |u| ≤ |t| → Small B (n+4+6) (G u) b) (hv : B^2*b*|t| ≤ 1) :
    Reach (dress (star (U t))) n (c*B) := by
  have ht := star_unit (hu.unit t)
  refine from_watch hn hB hc hh (dress_iso ht) (norm_dress ht) ?_
  intro p s X hl
  apply ((Watches.ball hl B (n+4)).move hB hu hg).mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hv (rowPrice_nn (n+4))])

end Scale
end Kitaev
