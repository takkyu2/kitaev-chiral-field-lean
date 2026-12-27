module

public import Chiral.BerryTrace
public import Chiral.BerryEdge
public import Chiral.Chern

/-!
# Angular coordinates of the negative line of the honeycomb symbol
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real Bloch
open scoped MatrixOrder

@[simp] theorem cp_norm (t : ℝ) : ‖circlePoint t‖ = 1 := by simp [circlePoint]
@[simp] theorem cp_zero : circlePoint 0 = 1 := by simp [circlePoint]
@[simp] theorem cp_pi : circlePoint π = -1 := Complex.exp_pi_mul_I
@[simp] theorem cp_neg_pi : circlePoint (-π) = -1 := by
  rw [circlePoint,Complex.ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I]

theorem cp_nonzero (t : ℝ) : circlePoint t ≠ 0 := Complex.exp_ne_zero _

theorem cp_deriv (t : ℝ) : HasDerivAt circlePoint (Complex.I*circlePoint t) t := by
  unfold circlePoint
  simpa [mul_comm] using ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp

theorem cp_smooth : ContDiff ℝ 2 circlePoint := by
  unfold circlePoint
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

variable {x y κ : ℝ} {z w : ℂ}

theorem angles_smooth (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (i j : Fin 2) :
    ContDiff ℝ 2 (fun p => angles (occupied x y κ) p i j) := by
  have ht : ContDiff ℝ 2 (fun p : Coord => (circlePoint p.1, circlePoint p.2)) :=
    (cp_smooth.comp contDiff_fst).prodMk (cp_smooth.comp contDiff_snd)
  rw [contDiff_iff_contDiffAt]
  intro p
  have hd := delta_pos hx hy hk (cp_norm p.1) (cp_norm p.2)
  have hh : ContDiffAt ℝ 2 (fun z : ℂ × ℂ => occupied x y κ z.1 z.2 i j)
      (circlePoint p.1,circlePoint p.2) := (occupied_smooth hd i j).of_le (by simp)
  exact hh.comp (f := fun p : Coord => (circlePoint p.1,circlePoint p.2)) p ht.contDiffAt

theorem angles_seams (V : ℂ → ℂ → Op (Fin 2)) (g : Op (Fin 2) → ℝ) :
    Seams (fun p => g (angles V p)) := by
  constructor <;> intro t <;> simp [angles]

theorem p00 (x y κ : ℝ) (z w : ℂ) :
    occupied x y κ z w 0 0 =
      ↑((1-(delta x y κ z w)⁻¹*(2*κ*S z w))/2 : ℝ) := by
  simp [occupied,symbol]
  ring

theorem entries (x y κ : ℝ) (z w : ℂ) :
    let M := occupied x y κ z w
    M = herm (M 0 0).re (1-(M 0 0).re) (M 1 0).re (M 1 0).im := by
  let M := occupied x y κ z w
  have ha : M 0 0 = ↑(M 0 0).re := by
    unfold M
    rw [p00,Complex.ofReal_re]
  have hc : M 0 1 = star (M 1 0) :=
    (congrArg (fun P : Op (Fin 2) => P 0 1) (occupied_star x y κ z w)).symm
  have hb : M 0 0 + M 1 1 = 1 := by
    simpa only [Matrix.trace,Fin.sum_univ_two,diag_apply] using occupied_trace x y κ z w
  change M = _
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · change M 0 1 = ↑(M 1 0).re - ↑(M 1 0).im * Complex.I
    rw [hc]
    apply Complex.ext <;> simp
  · exact (Complex.re_add_im (M 1 0)).symm
  change M 1 1 = ↑(1 - (M 0 0).re : ℝ)
  rw [Complex.ofReal_sub,Complex.ofReal_one,← ha]
  exact eq_sub_of_add_eq (by rw [add_comm,hb])

theorem sphere_entry (hd : 0 < delta x y κ z w) :
    let M := occupied x y κ z w
    (M 0 0).re * (1-(M 0 0).re) = (M 1 0).re*(M 1 0).re + (M 1 0).im*(M 1 0).im := by
  have h := congrArg (fun P : Op (Fin 2) => (P 0 0).re) (occupied_sq hd)
  rw [entries x y κ z w] at h
  simp [herm,Complex.mul_re,Complex.mul_im] at h
  dsimp
  linarith only [h]

def data (hx : Near x) (hy : Near y) (hk : κ ≠ 0) : MapData where
  a p := (angles (occupied x y κ) p 0 0).re
  c p := (angles (occupied x y κ) p 1 0).re
  d p := (angles (occupied x y κ) p 1 0).im
  ha := Complex.reCLM.contDiff.comp (angles_smooth hx hy hk 0 0)
  hc := Complex.reCLM.contDiff.comp (angles_smooth hx hy hk 1 0)
  hd := Complex.imCLM.contDiff.comp (angles_smooth hx hy hk 1 0)
  sa := angles_seams _ (fun P => (P 0 0).re)
  sc := angles_seams _ (fun P => (P 1 0).re)
  sd := angles_seams _ (fun P => (P 1 0).im)
  sphere p := sphere_entry (delta_pos hx hy hk (cp_norm p.1) (cp_norm p.2))

theorem represents (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    (data hx hy hk).Represents (occupied x y κ) :=
  fun p => entries x y κ (circlePoint p.1) (circlePoint p.2)

theorem off_entry (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (t s : ℝ) :
    (data hx hy hk).off t s = occupied x y κ (circlePoint t) (circlePoint s) 1 0 :=
  Complex.re_add_im _

end Berry
end Kitaev
