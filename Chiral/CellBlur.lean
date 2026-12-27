module

public import Chiral.TunedLocal
public import Chiral.UnitStep

/-!
# Realizing the three-cell nodal average without changing the Hamiltonian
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

variable {G F : Cell L → Obs L}

def stencil (x y : ℝ) (X Y Z : Obs L) := X + mix x y • (Y+Z-(X+X))

def cellBlur (x y : ℝ) (F : Cell L → Obs L) (p : Cell L) :=
  stencil x y (F p) (F (p+offset L 0)) (F (p-offset L 0))

theorem blur_layout (x y : ℝ) (A : Family) (L : ℕ) [NeZero L] :
    layout (blur x y A) L = cellBlur x y (layout A L) := by
  funext p
  have he : (⟨L,p,false⟩ : View).point (shift 0) = p+offset L 0 := by
    simp [View.point,shift,offset]
  have hf : (⟨L,p,false⟩ : View).point (-(shift 0)) = p-offset L 0 := by
    simp [View.point,shift,offset,sub_eq_add_neg]
  simp only [layout,blur,relocate,View.slide,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Complex.coe_smul,cellBlur,stencil]
  erw [he,hf]

theorem blur_total (x y : ℝ) (G : Cell L → Obs L) :
    (∑ p, cellBlur x y G p) = ∑ p, G p := by
  have he (q : Cell L) : (∑ p, G (p+q)) = ∑ p, G p := Equiv.sum_comp (Equiv.addRight q) G
  simp only [cellBlur,stencil,Finset.sum_add_distrib,← Finset.smul_sum,
    Finset.sum_sub_distrib,sub_eq_add_neg _ (offset L 0),he,sub_self,smul_zero,add_zero]

def blurCost (n : ℕ) := 1 + (shiftFee n + shiftFee n + (1+1))

theorem stencil_env (hx : Near x) (hy : Near y)
    (h₁ : Envelope p n X d 1) (h₂ : Envelope p n Y (shiftFee n*d) 1)
    (h₃ : Envelope p n Z (shiftFee n*d) 1) :
    Envelope p n (stencil x y X Y Z) (blurCost n*d) 1 := by
  have hm := mix_bounds hx hy
  have ht := ((h₂.add h₃).sub (h₁.add h₁)).shrink (u := mix x y)
    (by rw [abs_of_nonneg hm.1]; exact hm.2)
  apply (h₁.add ht).mono zero_le_one _ le_rfl
  exact le_of_eq (by unfold blurCost; ring)

theorem cell_env (hx : Near x) (hy : Near y) (hh : ∀ p, Envelope p n (F p) d 1) (p : Cell L) :
    Envelope p n (cellBlur x y F p) (blurCost n*d) 1 :=
  stencil_env hx hy (hh _) ((hh _).hop (offset_rad p 0)) ((hh _).hop (back_rad p 0))

theorem Ready.blur (ha : Ready A n d) (hx : Near x) (hy : Near y) :
    Ready (PlaneSpin.blur x y A) n (blurCost n*d) := by
  intro t ht
  have he : rad t.center (t.point (shift 0)) ≤ 1 := by
    have hv : size (shift 0) ≤ 1 := by decide
    rwa [t.radius (by omega : 2*1 < t.side) hv]
  have hf : rad t.center (t.point (-shift 0)) ≤ 1 := by
    have hv : size (-shift 0) ≤ 1 := by decide
    rwa [t.radius (by omega : 2*1 < t.side) hv]
  simp only [PlaneSpin.blur,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Complex.coe_smul]
  exact stencil_env hx hy (ha t ht) ((ha (t.slide _) ht).hop he) ((ha (t.slide _) ht).hop hf)

end PlaneSpin
end Kitaev
