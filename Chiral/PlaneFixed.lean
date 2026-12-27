module

public import Chiral.PlaneApprox

/-!
# A contraction argument for uniformly approximable vacuum columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

variable {S S' : Field → Prop} {X Y B : Field} {r q : ℝ}

theorem uniform_bound (h : ∀ p, ‖B p‖ ≤ r) : Uniform B :=
  ⟨max 0 r,le_max_left _ _,Eventually.of_forall fun p => (h p).trans (le_max_right _ _)⟩

theorem Uniform.mul (h : Uniform X) (k : Uniform Y) : Uniform (X*Y) := by
  obtain ⟨r,hr,hx⟩ := h
  obtain ⟨s,hs,hy⟩ := k
  refine ⟨r*s,mul_nonneg hr hs,?_⟩
  filter_upwards [hx,hy] with p hp hq
  exact Col.mul_small hp hq

theorem Fits.left (h : Fits S X) (hb : Uniform B)
    (hB : ∀ U, S U → Fits S' (B*U)) : Fits S' (B*X) := by
  apply Fits.closed
  obtain ⟨r,hr,hu⟩ := hb
  intro ε he
  obtain ⟨U,hU,hv⟩ := h (ε/(1+r)) (by positivity)
  refine ⟨B*U,hB U hU,?_⟩
  filter_upwards [hu,hv] with p hp hq
  rw [Pi.mul_apply,Pi.mul_apply,← mul_sub]
  refine (Col.mul_small hp hq).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem Fits.closeMul (h : Fits S X) (hb : Uniform X)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ U : Field,
      (∀ V, Fits S V → Fits S (U*V)) ∧ ∀ᶠ p in world, ‖B p - U p‖ ≤ ε) :
    Fits S (B*X) := by
  apply Fits.closed
  obtain ⟨r,hr,hu⟩ := hb
  intro ε he
  obtain ⟨U,hU,hv⟩ := hB (ε/(1+r)) (by positivity)
  refine ⟨U*X,hU _ h,?_⟩
  filter_upwards [hu,hv] with p hp hq
  rw [Pi.mul_apply,Pi.mul_apply,← sub_mul]
  refine (Col.mul_small hq hp).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem geometric_cut {r : ℝ} (hr : 0 ≤ r) (hq : q < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, q^n * r ≤ ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε/(1+r)) hq
  refine ⟨n,(mul_le_mul_of_nonneg_right hn.le hr).trans ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem solve_fit (hs : Linear S) (hx : Uniform X) (hy : Fits S Y)
    (hB : ∀ U, Fits S U → Fits S (B*U)) (hb : ∀ p, ‖B p‖ ≤ q) (hq : q < 1)
    (he : X = Y + B * X) : Fits S X := by
  obtain ⟨r,hr,hu⟩ := hx
  have hh : ∀ n : ℕ, ∃ Z, Fits S Z ∧ ∀ᶠ p in world, ‖X p - Z p‖ ≤ q^n * r := by
    intro n
    induction n with
    | zero =>
      refine ⟨0,by simpa using hy.scale hs 0,?_⟩
      simpa only [Pi.zero_apply,sub_zero,pow_zero,one_mul] using hu
    | succ n ih =>
      obtain ⟨Z,hZ,hz⟩ := ih
      refine ⟨Y+B*Z,hy.add (hB _ hZ) hs,?_⟩
      filter_upwards [hz] with p hp
      rw [he,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub,Pi.mul_apply,
        Pi.mul_apply,← mul_sub,pow_succ',mul_assoc]
      exact Col.mul_small (hb p) hp
  apply Fits.closed
  intro ε he'
  obtain ⟨n,hn⟩ := geometric_cut hr hq he'
  obtain ⟨Z,hZ,hz⟩ := hh n
  exact ⟨Z,hZ,hz.mono fun _ hh => hh.trans hn⟩

end Plane

end Defect
end Kitaev
