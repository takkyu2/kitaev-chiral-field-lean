module

public import Chiral.Nodes14

/-!
# From the integer witness to the determinant bound at one frequency
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Coeff

/-- t is measured in units of |1+z+w|². -/
def localU (L : ℕ) [NeZero L] (x : ℝ) := 1-avgV L x
def pencilRatio (x u : ℝ) := (1 + 2*u)^2 / 9 + 4*u^2 / x

theorem localU_eq (L : ℕ) [NeZero L] {x : ℝ} (hx : 0 < x) :
    localU L x = meanCell (fun i : Cell L => x / (x + bandSq i)) := by
  rw [localU,avgV,← mean_const (L := L) 1,← mean_sub]
  congr 1
  ext i
  have hn : 0 ≤ bandSq i := sq_nonneg _
  rw [v]; field_simp; ring

theorem localU_nn (L : ℕ) [NeZero L] {x : ℝ} (hx : 0 < x) :
    0 ≤ localU L x := by
  rw [localU_eq L hx]
  exact mean_nn (by intros; unfold bandSq; positivity)

theorem ratio_pos {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) : 0 < pencilRatio x u := by
  unfold pencilRatio; positivity

theorem ratio_mono {x u v : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : u ≤ v) :
    pencilRatio x u ≤ pencilRatio x v := by
  unfold pencilRatio
  gcongr

theorem ratio_num {x : ℝ} (hx : 0 < x) {q u : Vector} (hq : 0 < ev x q) :
    pencilRatio x (ev x u / ev x q) = ev x (numerator q u) / (9*x*(ev x q)^2) := by
  rw [ev_numerator,pencilRatio]; field_simp; ring

theorem ratio_bound (hL : 29 ≤ L) {x : ℝ} (hx : 0 < x) :
    pencilRatio x (localU L x) ≤ ev x (numerator Q U) / (9*x*(ev x Q)^2) := by
  have hq : 0 < ev x Q := lt_of_lt_of_le (by simp [ev]) (ev_under hx.le Q_under)
  rw [← ratio_num hx hq]
  exact ratio_mono hx (localU_nn L hx) ((le_div_iff₀ hq).mpr
    (quadrature hx Q U (by rw [Q_len]; exact hL) hq Q_series))

def prodPoly (x : ℝ) (d : ℤ) (p : Vector) :=
  ev x (linear d p) / (d:ℝ)^(2*p.length)

theorem prod_nil (x : ℝ) (d : ℤ) : prodPoly x d [] = 1 := by
  simp [prodPoly,linear,ev]

theorem prod_cons {d : ℤ} (hd : 0 < d) (x : ℝ) (a : ℤ) (p : Vector) :
    prodPoly x d (a::p) = (x+((a:ℝ)/d)^2)*prodPoly x d p := by
  have hh : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [prodPoly,ev_linear,prodPoly,List.length_cons,Nat.mul_add,mul_one,pow_add]
  field_simp
  ring

theorem prod_pos {d : ℤ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) (p : Vector) :
    0 < prodPoly x d p := by
  induction p with
  | nil => simp [prod_nil]
  | cons a p ih => rw [prod_cons hd]; positivity

theorem witness_le {x : ℝ} (hx : 0 < x) :
    (lead:ℝ) * prodPoly x scaleD lower ≤ ev x Q := by
  have hd : 0 < (scaleD:ℝ) := by norm_num [scaleD]
  have he := ev_under hx.le lower_poly
  rw [ev_scale,ev_scale,Int.cast_pow] at he
  rw [prodPoly,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (ev x Q)]
  exact he

theorem witness_ge {x : ℝ} (hx : 0 < x) :
    ev x (numerator Q U) ≤ 9*(lead:ℝ)^2 * prodPoly x scaleD upper := by
  have hd : 0 < (scaleD:ℝ) := by norm_num [scaleD]
  have he := ev_under hx.le upper_poly
  rw [ev_scale,ev_scale,Int.cast_pow,Int.cast_mul,Int.cast_mul,Int.cast_ofNat] at he
  rw [prodPoly,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (ev x _)]
  linarith only [he]

theorem ratio_products (hL : 29 ≤ L) {x : ℝ} (hx : 0 < x) :
    pencilRatio x (localU L x) ≤ prodPoly x scaleD upper / (x * prodPoly x scaleD lower ^ 2) := by
  have hd : 0 < scaleD := by decide
  have hp : 0 < (lead:ℝ) := by exact_mod_cast (by decide : 0 < lead)
  have hl := prod_pos hd hx lower
  have hu := prod_pos hd hx upper
  refine (ratio_bound hL hx).trans ?_
  calc
    _ ≤ 9*(lead:ℝ)^2 * prodPoly x scaleD upper / (9*x*((lead:ℝ) * prodPoly x scaleD lower)^2) := by
      gcongr
      · exact witness_ge hx
      exact witness_le hx
    _ = _ := by field_simp

end Defect
end Kitaev
