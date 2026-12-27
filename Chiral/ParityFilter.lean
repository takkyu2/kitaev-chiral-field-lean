module

public import Chiral.Polar

/-!
# Time reversal signs for the multilinear filters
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

variable {A B C : Family} {s : ℕ} {c e : ℝ}
variable {z₁ z₂ z₃ : ℂ}

def Signed (z : ℂ) (A : Family) := Echo A (z • A)

theorem Signed.add (ha : Signed z A) (hb : Signed z B) :
    Signed z (fun t => A t+B t) := by
  change Echo (A+B) (z • (A+B))
  rw [smul_add]
  exact Echo.add ha hb

theorem Signed.real (ha : Signed z A) (c : ℝ) :
    Signed z (fun t => c • A t) := by
  have hh := Echo.smul ha c
  rw [Complex.star_def,Complex.conj_ofReal,smul_comm (c:ℂ) z,Complex.coe_smul] at hh
  exact hh

theorem Signed.neg (ha : Signed z A) : Signed z (fun t => -A t) := by
  simpa only [neg_one_smul] using ha.real (-1)

theorem Signed.zero (z : ℂ) : Signed z (fun _ => 0) := by
  change Echo 0 (z • (0 : Family))
  rw [smul_zero]
  exact echo_zero

theorem Signed.sum {ι : Type} (s : Finset ι) {F : ι → Family} (h : ∀ i, Signed z (F i)) :
    Signed z (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Signed.zero z
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Signed.comm (ha : Signed z₁ A) (hb : Signed z₂ B) :
    Signed (z₁*z₂) (fun t => bracket (A t) (B t)) := by
  have hh := Echo.comm ha hb
  have he (t : View) : bracket ((z₁ • A) t) ((z₂ • B) t) =
      (z₁*z₂) • bracket (A t) (B t) := by
    simp only [bracket,Pi.smul_apply,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm z₂ z₁,
      smul_sub]
  simp only [he] at hh
  exact hh

theorem act_scalar (H : Obs L) (D : Frame (Space L)) (f : ℝ → ℝ) (z : ℂ) (X : Obs L) :
    act H D f (z • X) = z • act H D f X := by
  simp only [act,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,smul_comm _ z]

theorem Signed.slow (ha : Signed z A) (hx : Near x) (hy : Near y) (hw : 0 < w) :
    Signed z (fun t => PlaneSpin.slow x y w (A t)) := by
  have hh := Echo.slow_spin ha hx hy hw
  simp only [Pi.smul_apply,PlaneSpin.slow,channel,act_scalar] at hh
  exact hh

theorem Signed.tilt (ha : Signed z A) (hx : Near x) (hy : Near y) (hw : 0 < w) :
    Signed z (fun t => PlaneSpin.tilt x y w (A t)) := by
  have hh := Echo.tilt_spin ha hx hy hw
  simp only [Pi.smul_apply,PlaneSpin.tilt,Frequency.generator,act_scalar] at hh
  exact hh

theorem Signed.two (ha : Signed z₁ A) (hb : Signed z₂ B)
    (hx : Near x) (hy : Near y) (hw : 0 < w) :
    Signed (z₁*z₂) (fun t => bicom x y w (A t) (B t)) :=
  ((ha.add (ha.slow hx hy hw)).comm (hb.tilt hx hy hw)).real (1/2)

theorem Signed.three (ha : Signed z₁ A) (hb : Signed z₂ B) (hc : Signed z₃ C)
    (hx : Near x) (hy : Near y) (hw : 0 < w) :
    Signed (z₁*z₂*z₃) (fun t => tricom x y w (A t) (B t) (C t)) :=
  ((((ha.add ha).add (ha.slow hx hy hw)).comm (hb.tilt hx hy hw)).comm
    (hc.tilt hx hy hw)).real (1/6)

theorem signed_spin (i : Strip) (a : Axis) :
    Signed (-1) (fun t => σ (t.site i) a) := by
  have hh := echo_word [(i,a)]
  have he : word [(i,a)] = fun t => σ (t.site i) a := by
    funext t; simp [word,View.op,View.atom]
  simp only [mirror,List.length_cons,List.length_nil,zero_add,pow_one,he] at hh
  exact hh

end PlaneSpin
end Kitaev
