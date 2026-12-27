module

public import Chiral.FlowEnvelope

/-!
# Volume independent Lipschitz propagation of localized observables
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

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

variable {J K : Obs L} {a₀ b₀ t t' δ : ℝ}

theorem twin_poly (hn : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : u ≤ w) (h : v ≤ w)
    (n m : ℕ) : (1+u^n)*(1+v^m) ≤ 4*(1+w^(n+m)) := by
  rcases le_total w 1 with h₁|h₁
  · have hh : (1+u^n)*(1+v^m) ≤ (1+1)*(1+1) := by
      exact mul_le_mul (add_le_add_right (pow_le_one₀ hn (hu.trans h₁)) _)
        (add_le_add_right (pow_le_one₀ hv (h.trans h₁)) _) (by positivity) (by norm_num)
    linarith only [hh,pow_nonneg hw (n+m)]
  have hx : 1+u^n ≤ 2*w^n := by
    linarith only [pow_le_pow_left₀ hn hu n,show 1 ≤ w^n from one_le_pow₀ h₁]
  have hy : 1+v^m ≤ 2*w^m := by
    linarith only [pow_le_pow_left₀ hv h m,show 1 ≤ w^m from one_le_pow₀ h₁]
  apply (mul_le_mul hx hy (by positivity) (by positivity)).trans
  rw [pow_add]; linarith

def moveBill (n : ℕ) := 4*flowBill n*bracketCost n*flowBill (n+4)

theorem moveBill_nn (n : ℕ) : 0 ≤ moveBill n := by
  have h := zero_le_one.trans (flowBill_one n)
  have k := zero_le_one.trans (flowBill_one (n+4))
  have l := bracketCost_nn n
  unfold moveBill; positivity

theorem move_cost (hd : 0 ≤ d) (hc : 0 ≤ c) (h : t' ∈ Set.uIcc 0 t) (n : ℕ) :
    flowBill n * (bracketCost n*(1:ℝ)^2*(flowBill (n+4)*d*(1+|t'|^(n+4)))*c)*
      (1+|t-t'|^n) ≤ moveBill n*d*c+moveBill n*d*c*|t|^(n+4+n) := by
  have he : |t-t'| ≤ |t| := by
    rcases Set.mem_uIcc.mp h with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (h.1.trans h.2)]; linarith [h.1]
    rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (h.1.trans h.2)]; linarith [h.2]
  have hh := twin_poly (abs_nonneg t') (abs_nonneg (t-t')) (abs_nonneg t)
    (elapsed h) he (n+4) n
  have hb := bracketCost_nn n
  have h₁ := zero_le_one.trans (flowBill_one n)
  have h₂ := zero_le_one.trans (flowBill_one (n+4))
  have hg := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ flowBill n*bracketCost n*flowBill (n+4)*d*c by positivity)
  unfold moveBill
  linarith only [hg]

theorem move_env (ha : H.IsHermitian) (hv : Speed H 1 patchV)
    (hb : K.IsHermitian) (hw : Speed K 1 patchV)
    (hc : Scale.Small 1 (n+4) (H-K) c) (hx : Envelope p (n+4) X d 1)
    (ht : t' ∈ Set.uIcc 0 t) :
    Envelope p n (evolve K (t-t') (bracket (H-K) (evolve H t' X)))
      (moveBill n*d*c+moveBill n*d*c*|t|^(n+4+n)) 1 := by
  have hX := flow_env ha hv hx t'
  rw [← Nat.cast_one (R := ℝ)] at hX
  have hh := hX.bracket (by norm_num : (0:ℕ) < 1) hc
  rw [Nat.cast_one] at hh
  have he : ∀ X Y : Obs L, bracket X Y = -bracket Y X := by
    intro X Y; rw [bracket,bracket,neg_sub]
  rw [he]
  have hu := flow_env hb hw hh.neg (t-t')
  exact hu.mono zero_le_one (move_cost hx.nn hc.nn ht n) le_rfl

end PlaneSpin
end Kitaev
