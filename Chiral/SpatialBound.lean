module

public import Chiral.Spatial
public import Chiral.LocalBand

/-!
# Exponential band width and local scalar action from slow spatial profiles
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ} {C : Obs L → Prop}

variable {T : SitePath L}

theorem endpoints (T : SitePath L) (w : Cell L → ℝ) :
    put T (rise w 0) = put T 0 ∧ put T (rise w 1) = put T (finish w 0) ∧
      put T (finish w 1) = put T 1 := by
  simp [put,rise,finish]

theorem transfer_bound (hL : 64 ≤ L) (h : Regular T a) (hg : SlowGap T g) (hp : 0 < g)
    {F : Frame (Space L)} (hD : Diagonalizes (put T 0) D) (hF : Diagonalizes (put T 1) F)
    (hi : Indist (band D) i (L/8) (s*exp (-(t*L)))) (hs : 0 ≤ s) :
    Indist (band F) i (L/32)
      ((2*s + 8*routeFactor a (pace a) g) * exp (-(min t (exponent (pace a+1) g/128)*L))) := by
  obtain ⟨he,hx,hy⟩ := endpoints T (ramp i (L/32))
  rw [← he] at hD
  rw [← hy] at hF
  have hw := local_route (by omega : 2 ≤ L) (by omega : 0 < L/32) hp
    (inward hL i h hg) (outward hL i h hg) hx hD hF (hi.mono (by omega) le_rfl)
  exact hw.mono le_rfl (route_rate hL h.nonneg hp _ hs _)

theorem uniform_slow (L : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Slow (fun _ : Cell L => t) := by
  refine ⟨fun _ => ht,fun p q => ?_⟩
  rw [sub_self,abs_zero,mul_zero]
  positivity

theorem constant_gap (hg : SlowGap T g) :
    g ≤ E (put T 1) 4 - E (put T 1) 3 :=
  hg _ (uniform_slow L ⟨zero_le_one,le_rfl⟩)

theorem slow_lower (hL : 64 ≤ L) (h : Regular T a) (hg : SlowGap T g) (hp : 0 < g)
    {F : Frame (Space L)} (hD : Diagonalizes (put T 0) D) (hF : Diagonalizes (put T 1) F)
    (hi : ∀ i, Indist (band D) i (L/8) (s*exp (-(t*L)))) (hs : 0 ≤ s) (ht : 0 < t) :
    let c := min t (exponent (pace a+1) g/128)
    let C := 2*s + 8*routeFactor a (pace a) g
    0 < c ∧ 0 ≤ C ∧ (∀ i, Indist (band F) i (L/32) (C*exp (-(c*L)))) ∧
      E (put T 1) 3 - E (put T 1) 1 ≤ 2*a*L^2*(C*exp (-(c*L))) := by
  have hw (i) := transfer_bound hL h hg hp hD hF (hi i) hs
  have hu := exponent_pos (pace a+1) hp
  have ha := h.nonneg
  have hn : 0 ≤ 2*s + 8*routeFactor a (pace a) g := by unfold routeFactor; positivity
  refine ⟨lt_min ht (by positivity),hn,hw,?_⟩
  exact split (by omega) hF (h.layer (uniform_slow L ⟨zero_le_one,le_rfl⟩)) (by positivity)
    (fun i => (hw i).mono (by omega) le_rfl)

end Thermal
end Kitaev
