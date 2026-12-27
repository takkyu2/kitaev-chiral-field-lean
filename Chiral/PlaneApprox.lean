module

public import Chiral.PlaneDegree

/-!
# Uniform approximation of spin columns on sufficiently large tori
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

def Fits (S : Field → Prop) (X : Field) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y, S Y ∧ ∀ᶠ p in world, ‖X p - Y p‖ ≤ ε

def Uniform (X : Field) : Prop := ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ p in world, ‖X p‖ ≤ r

def Linear (S : Field → Prop) :=
  (∀ X Y, S X → S Y → S (X+Y)) ∧ (∀ (c : ℂ) X, S X → S (c • X))

def Layer (n : ℕ) (X : Field) : Prop := ∃ r, Span n X r
def FiniteWord (X : Field) : Prop := ∃ n, Layer n X
def Good (X : Field) := Fits FiniteWord X

variable {r : ℝ} {n : ℕ} {S S' : Field → Prop} {X Y : Field}

theorem exact_fit (h : S X) : Fits S X := by
  intro ε he
  exact ⟨X,h,Eventually.of_forall fun p => by simpa using he.le⟩

theorem Fits.mono (h : Fits S X) (h₁ : ∀ Y, S Y → S' Y) : Fits S' X := by
  intro ε he
  obtain ⟨Y,hY,hy⟩ := h ε he
  exact ⟨Y,h₁ _ hY,hy⟩

theorem Fits.uniform (h : Fits S X) (h₁ : ∀ Y, S Y → Uniform Y) : Uniform X := by
  obtain ⟨Y,hY,hy⟩ := h 1 zero_lt_one
  obtain ⟨u,hu,hb⟩ := h₁ Y hY
  refine ⟨1+u,by positivity,?_⟩
  filter_upwards [hy,hb] with p hp hq
  have ht := norm_add_le (X p - Y p) (Y p)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add hp hq)

theorem Fits.closed (h : Fits (Fits S) X) : Fits S X := by
  intro ε he
  obtain ⟨Y,hY,hy⟩ := h (ε/2) (by positivity)
  obtain ⟨Z,hZ,hz⟩ := hY (ε/2) (by positivity)
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hy,hz] with p hp hq
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hp hq).trans (by linarith))

theorem Fits.add (h : Fits S X) (k : Fits S Y) (hs : Linear S) : Fits S (X+Y) := by
  intro ε he
  obtain ⟨U,hU,hu⟩ := h (ε/2) (by positivity)
  obtain ⟨V,hV,hv⟩ := k (ε/2) (by positivity)
  refine ⟨U+V,hs.1 _ _ hU hV,?_⟩
  filter_upwards [hu,hv] with p hp hq
  exact (Col.diff_add hp hq).trans (by linarith)

theorem Fits.scale (h : Fits S X) (hs : Linear S) (c : ℂ) : Fits S (c • X) := by
  intro ε he
  obtain ⟨U,hU,hu⟩ := h (ε/(1+‖c‖)) (by positivity)
  refine ⟨c • U,hs.2 _ _ hU,?_⟩
  filter_upwards [hu] with p hp
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul]
  rw [le_div_iff₀' (by positivity)] at hp
  linarith only [hp,norm_nonneg (X p - U p)]

theorem linear_layer (n : ℕ) : Linear (Layer n) := by
  constructor
  · rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.add k⟩
  rintro z _ ⟨_,h⟩
  exact ⟨_,h.scale z⟩

theorem linear_word : Linear FiniteWord := by
  constructor
  · rintro _ _ ⟨n,_,h⟩ ⟨m,_,k⟩
    exact ⟨_,_,(h.raise (le_max_left n m)).add (k.raise (le_max_right n m))⟩
  rintro z _ ⟨_,_,h⟩
  exact ⟨_,_,h.scale z⟩

theorem Layer.uniform (h : Layer n X) : Uniform X := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,hr.nonneg,Eventually.of_forall hr.bound⟩

theorem FiniteWord.uniform (h : FiniteWord X) : Uniform X := by
  obtain ⟨_,h⟩ := h
  exact h.uniform

theorem Good.uniform (h : Good X) : Uniform X :=
  Fits.uniform h fun _ => FiniteWord.uniform

end Plane

end Defect
end Kitaev
