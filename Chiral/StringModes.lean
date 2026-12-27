module

public import Chiral.BulkString

/-!
# Density of the modes measured by finite pairs of spin strings
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open MeasureTheory
open scoped Topology
variable {V W : Symbol} {a b : Fin 2} {u v : ℕ × ℕ} {ε : ℝ}

abbrev TrigSpace := C(Momentum,ℂ)

def term (u v : ℕ × ℕ) (c : ℂ) : TrigSpace :=
  ⟨fun z => c * mode u z * star (mode v z),
    (continuous_const.mul (mode_cont u)).mul (mode_cont v).star⟩

inductive Trig : TrigSpace → Prop
| mono (u v : ℕ × ℕ) (c : ℂ) : Trig (term u v c)
| add {f g : TrigSpace} (hf : Trig f) (hg : Trig g) : Trig (f + g)

theorem mode_add (u v : ℕ × ℕ) (z : Momentum) :
    mode (u+v) z = mode u z * mode v z := by simp [mode,pow_add]; ring

theorem Trig.mul {f g : TrigSpace} (hf : Trig f) (hg : Trig g) : Trig (f * g) := by
  induction hf with
  | mono u v c =>
    induction hg with
    | mono r s d =>
      have h : term u v c * term r s d = term (u+r) (v+s) (c*d) := by
        ext1 z
        simp only [term,ContinuousMap.mul_apply,ContinuousMap.coe_mk,mode_add,star_mul]
        ring
      rw [h]
      exact mono _ _ _
    | add _ _ h₁ h₂ => rw [mul_add]; exact add h₁ h₂
  | add _ _ h₁ h₂ => rw [add_mul]; exact add h₁ h₂

theorem Trig.conj {f : TrigSpace} (hf : Trig f) : Trig (star f) := by
  induction hf with
  | mono u v c =>
    have h : star (term u v c) = term v u (star c) := by
      ext1 z
      simp only [term,ContinuousMap.star_apply,ContinuousMap.coe_mk,star_mul,star_star]
      ring
    rw [h]
    exact mono _ _ _
  | add _ _ h₁ h₂ => rw [star_add]; exact add h₁ h₂

theorem const_term (c : ℂ) : term 0 0 c = ContinuousMap.const _ c := by
  ext1 z
  simp [term,mode]

def trigs : StarSubalgebra ℂ TrigSpace where
  carrier := {f | Trig f}
  add_mem' := Trig.add
  mul_mem' := Trig.mul
  zero_mem' := by simpa [const_term] using Trig.mono 0 0 0
  one_mem' := by simpa [const_term] using Trig.mono 0 0 1
  algebraMap_mem' c := by
    change Trig (ContinuousMap.const _ c)
    rw [← const_term]
    exact Trig.mono _ _ _
  star_mem' := Trig.conj

theorem trigs_dense : trigs.topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro z t h
  by_cases hx : z.1 = t.1
  · refine ⟨_,⟨term (0,1) 0 1,Trig.mono _ _ _,rfl⟩,?_⟩
    change term (0,1) 0 1 z ≠ term (0,1) 0 1 t
    simpa [term,mode] using (show (z.2:ℂ) ≠ (t.2:ℂ) from
      fun he => h (Prod.ext hx (Circle.coe_injective he)))
  refine ⟨_,⟨term (1,0) 0 1,Trig.mono _ _ _,rfl⟩,?_⟩
  change term (1,0) 0 1 z ≠ term (1,0) 0 1 t
  simpa [term,mode] using (show (z.1:ℂ) ≠ (t.1:ℂ) from fun he => hx (Circle.coe_injective he))

end Effective
end Kitaev
