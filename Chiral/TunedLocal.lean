module

public import Chiral.SeedTune

/-!
# Local moment bounds for the tuned second and third order residuals
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

def counterFee (d : ℝ) (n : ℕ) := 2*(2*d)*2^n
def oddFee (n : ℕ) := (starBill cutEnergy n + starBill cutEnergy n) + 2*(massFee*6)*2^n
def resFee₂ (n : ℕ) := evenCost₂ n + counterFee fee₂ n
def resFee₃ (n : ℕ) := (evenCost₃ n + counterFee fee₃ n) + oddFee n

theorem counter_env (hc : Corrects x y A (d*u)) (t : View) (n : ℕ) :
    Envelope t.center n (counter x y A t) (counterFee d n * u) 1 := by
  apply (fixed_piece (counter_piece hc t) n).mono zero_le_one _ le_rfl
  exact le_of_eq (by norm_num [counterFee]; ring)

theorem odd_env (hx : Near x) (hy : Near y) (t : View) (n : ℕ) :
    Envelope t.center n (removeOdd x y t) (oddFee n) 1 := by
  have ha := star_env hx hy cutEnergy_pos (t.center,t.flip) n
  have hb := star_env hx hy cutEnergy_pos (t.center,!t.flip) n
  apply ((ha.add hb).sub (fixed_piece (mass_piece hx hy t) n)).mono zero_le_one _ le_rfl
  norm_num [oddFee]

theorem tuned₂_env (hx : Near x) (hy : Near y) (hu : Weak J h u)
    (t : View) (ht : 16 < t.side) (n : ℕ) :
    Envelope t.center n (residual₂ x y J h t) (resFee₂ n * u^2) 1 := by
  rw [resFee₂,add_mul]
  exact (two_env hx hy hu t ht n).sub (counter_env (correct₂ hx hy hu) t n)

theorem even₃_env (hx : Near x) (hy : Near y) (hu : Weak J h u)
    (t : View) (ht : 16 < t.side) (n : ℕ) :
    Envelope t.center n (removeEven x y (evenThree x y J h) t)
      ((evenCost₃ n + counterFee fee₃ n) * u^3) 1 := by
  rw [add_mul]
  exact (three_env hx hy hu t ht n).sub (counter_env (correct₃ hx hy hu) t n)

theorem tuned₃_env (hx : Near x) (hy : Near y) (hu : Weak J h u)
    (t : View) (ht : 16 < t.side) (n : ℕ) :
    Envelope t.center n (residual₃ x y J h t) (resFee₃ n * u^3) 1 := by
  rw [resFee₃,add_mul]
  apply (even₃_env hx hy hu t ht n).add
  have he := odd_env hx hy t n
  apply (he.smul (Coupled.product h)).mono zero_le_one _ le_rfl
  rw [Complex.norm_real,Real.norm_eq_abs,mul_comm (oddFee n)]
  exact mul_le_mul_of_nonneg_right hu.product he.nn

def Ready (A : Family) (n : ℕ) (d : ℝ) :=
  ∀ t : View, 16 < t.side → Envelope t.center n (A t) d 1

theorem Ready.localize (ha : Ready A n d) : Localized A n d :=
  (eventually_large 17).mono fun t ht => ha t ht

theorem Ready.nn (ha : Ready A n d) : 0 ≤ d := (ha ⟨18,0,false⟩ (by decide)).nn

theorem ready₂ (hx : Near x) (hy : Near y) (hu : Weak J h u) (n : ℕ) :
    Ready (residual₂ x y J h) n (resFee₂ n * u^2) :=
  fun t ht => tuned₂_env hx hy hu t ht n

theorem ready₃ (hx : Near x) (hy : Near y) (hu : Weak J h u) (n : ℕ) :
    Ready (residual₃ x y J h) n (resFee₃ n * u^3) :=
  fun t ht => tuned₃_env hx hy hu t ht n

theorem resFee₂_nn (n : ℕ) : 0 ≤ resFee₂ n := by
  simpa using (ready₂ near_one near_one zeroWeak n).nn

theorem resFee₃_nn (n : ℕ) : 0 ≤ resFee₃ n := by
  simpa using (ready₃ near_one near_one zeroWeak n).nn

end PlaneSpin
end Kitaev
