module

public import Chiral.CoeffList

/-!
# A one-sided quadrature at every positive imaginary frequency
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

namespace Coeff

def alt (n : ℕ) : Vector → ℤ
  | [] => 0
  | a :: p => a * moment n - alt (n+1) p

def series : Vector → Vector
  | [] => []
  | _ :: p => alt 1 p :: series p

theorem alt_eq (p : Vector) (n : ℕ) (hn : n + p.length ≤ L) :
    meanCell (fun i : Cell L => (bandSq i)^n * ev (-bandSq i) p) = (alt n p : ℝ) := by
  induction p generalizing n with
  | nil => simp [ev,alt,mean_const]
  | cons a p ih =>
    have he (t : ℝ) : t^n * ev (-t) (a::p) = a*t^n - t^(n+1)*ev (-t) p := by
      rw [ev,pow_succ]; ring
    simp only [List.length_cons] at hn
    simp_rw [he]
    rw [mean_sub,mean_scale,moment_eq (L := L) (by omega : n < L),ih (n+1) (by omega),
      alt,Int.cast_sub,Int.cast_mul,Int.cast_natCast]

def v (x t : ℝ) := t / (x + t)
def avgV (L : ℕ) [NeZero L] (x : ℝ) := meanCell (fun i : Cell L => v x (bandSq i))

theorem v_step {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (a : ℤ) (p : Vector) :
    ev (-t) (a::p) * v x t =
      a * v x t + (x * (ev (-t) p * v x t) - t^1 * ev (-t) p) := by
  have hp : 0 < x+t := by positivity
  rw [ev,v]; field_simp; ring

theorem series_eq {x : ℝ} (hx : 0 < x) (p : Vector) (hp : p.length ≤ L) :
    meanCell (fun i : Cell L => ev (-bandSq i) p * v x (bandSq i)) =
      ev x p * avgV L x - ev x (series p) := by
  induction p with
  | nil => simp [series,ev,mean_const]
  | cons a p ih =>
    have he (i : Cell L) := v_step hx (sq_nonneg ‖1+root i.1+root i.2‖) a p
    change ∀ i : Cell L, ev (-bandSq i) (a::p) * v x (bandSq i) =
        a * v x (bandSq i) + (x * (ev (-bandSq i) p * v x (bandSq i)) -
          (bandSq i)^1 * ev (-bandSq i) p) at he
    simp only [List.length_cons] at hp
    simp_rw [he]
    rw [mean_add,mean_sub,mean_scale,mean_scale,ih (by omega),alt_eq _ _ (by omega),
      ev,series,ev]
    unfold avgV
    ring

theorem quadrature {x : ℝ} (hx : 0 < x) (q u : Vector)
    (hp : (times q q).length ≤ L)
    (hq : 0 < ev x q)
    (hs : under (times q (plus q (scale (-1) u))) (series (times q q)) = true) :
    (1-avgV L x) * ev x q ≤ ev x u := by
  have hf (i : Cell L) : 0 ≤ ev (-bandSq i) (times q q) * v x (bandSq i) := by
    rw [ev_times]
    exact mul_nonneg (mul_self_nonneg _) (by unfold v bandSq; positivity)
  have hh := mean_nn hf
  rw [series_eq hx _ hp,ev_times] at hh
  have ht := ev_under hx.le hs
  rw [ev_times,ev_plus,ev_scale,Int.cast_neg,Int.cast_one] at ht
  apply le_of_mul_le_mul_left _ hq
  linarith only [hh,ht]

end Coeff
end Defect
end Kitaev
