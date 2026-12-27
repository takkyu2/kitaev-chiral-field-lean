module

public import Chiral.ExteriorGauge

/-!
# Agreement with a flat hopping matrix on the cleared region
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

open Patch (cell)
variable {L : ℕ} [NeZero L] {p : Cell L} {r s : ℕ} {T : Obs L}

namespace Away

theorem link_fit (h : Away p r T) (hs : s+1 ≤ r) (g : Gauge L) (a : Bool) :
    Agree p s 1 (Matter.link (Paths.shift L a (h.change g)))
      (Matter.link (dress h.basic (Paths.shift L a g))) := by
  apply link_agree
  · intro u v huv
    have hv : v ≠ u+step a := by rintro rfl; exact huv.not_ge (rad_step u a)
    rw [Paths.shift,shift_entry,ite_eq_right hv]
  · intro u v huv
    have hv : v ≠ u+step a := by rintro rfl; exact huv.not_ge (rad_step u a)
    rw [dress,basic,star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,
      diagonal_mul,Paths.shift,shift_entry,ite_eq_right hv,mul_zero,zero_mul]
  intro u v hu
  rw [dress,basic,star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul,Pi.star_apply,sign_star,Paths.shift,Paths.shift,shift_entry,shift_entry,
    h.changed,delta,sign₂_add,sign₂_add,h.edge_fix a (by omega : rad p u + 1 ≤ r)]
  split
  next hv => subst v; ring
  simp

theorem basic_fit (h : Away p r T) (hs : s+1 ≤ r) (g : Gauge L) (x y κ : ℝ) :
    Agree p s 2 (matrix (h.change g) x y κ) (dress (twice h.basic) (matrix g x y κ)) := by
  have hx := h.link_fit hs g false
  have hy := h.link_fit hs g true
  have hz := link_identity (p := p) (R := s)
  have ha := ((hz.add (hx.smul x)).add (hy.smul y)).weaken (by decide : 1 ≤ 2)
  have hb := ((hx.mul hy).add (hy.mul hz)).add (hz.mul hx)
  have hc := ((hy.mul hx).add (hz.mul hy)).add (hx.mul hz)
  rw [Paths.matrix,Paths.matrix,← Matter.generator_dress h.basic_unit]
  simp only [Matter.generator,Matter.massOp,Matter.current,Matter.loop,
    star_add,star_mul,Matter.link_star]
  exact ha.add (((hb.sub hc).smul Complex.I).smul κ)

theorem matrix_fit (h : Away p r T) (hs : s+1 ≤ r) (g : Gauge L) (x y κ : ℝ) :
    Agree p s 2 (matrix (h.change g) x y κ) (dress h.gauge (matrix g x y κ)) := by
  have hh := h.basic_fit hs g x y κ
  refine ⟨hh.spread,fun i j hi => ?_⟩
  rw [h.gauge_entry]
  by_cases hv : 2 < rad (cell i) (cell j)
  · have he := hh.rows i j hi
    rw [hh.spread i j hv,h.twice_basic,dress,star_eq_conjTranspose,diagonal_conjTranspose,
      mul_diagonal,diagonal_mul,Pi.star_apply,sign_star] at he
    have hn (e : Bit) : sign₂ e ≠ 0 := by unfold sign₂; split <;> simp
    have ht := (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (hn _))).resolve_left (hn _)
    rw [hh.spread i j hv,ht,mul_zero,zero_mul]
  have ht := rad_triangle p (cell i) (cell j)
  rw [hh.rows i j hi,h.twice_basic,dress,star_eq_conjTranspose,diagonal_conjTranspose,
    mul_diagonal,diagonal_mul,Pi.star_apply,sign_star,h.parity_inside i (by omega),
    h.parity_inside j (by omega)]

end Away

end Shell
end Kitaev
