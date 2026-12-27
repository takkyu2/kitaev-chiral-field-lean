module

public import Chiral.Modulate

/-!
# Separating finitely many principal waves from a controlled nuclear remainder
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A B G : Op n}
variable {u v w : n → ℂ} {Q : (n → ℂ) → Prop} {a b c t h r : ℝ}
variable {K J M N : ℕ}

def Packed (Q : (n → ℂ) → Prop) (A : Op n) (a b : ℝ) :=
  ∃ P R, Leading Q P a ∧ Nuclear R b ∧ A = P+R

namespace Packed

omit [DecidableEq n] in
theorem full (h : Packed Q A a b) : Nuclear A (a+b) := by
  obtain ⟨P,R,hp,hr,rfl⟩ := h
  exact hp.cost.add hr

omit [DecidableEq n] in
theorem raise (h : Packed Q A a b) {b' : ℝ} (ha : a ≤ c) (hb : b ≤ b') : Packed Q A c b' := by
  obtain ⟨P,R,hp,hr,rfl⟩ := h
  exact ⟨_,_,hp.raise ha,hr.raise hb,rfl⟩

theorem left (h : Packed Q A a b) (hg : ‖G‖ ≤ 1) : Packed Q (G*A) a b := by
  obtain ⟨P,R,hp,hr,rfl⟩ := h
  exact ⟨_,_,hp.left hg,hr.left hg,mul_add _ _ _⟩

omit [DecidableEq n] in
theorem add (h : Packed Q A a b) {b' : ℝ} (h' : Packed Q B c b') :
    Packed Q (A+B) (a+c) (b+b') := by
  obtain ⟨P,R,hp,hr,rfl⟩ := h
  obtain ⟨V,W,hv,hw,rfl⟩ := h'
  exact ⟨_,_,hp.add hv,hr.add hw,add_add_add_comm _ _ _ _⟩

omit [DecidableEq n] in
theorem modulated (h : Packed Q A a b) {z : n → ℂ} {f : n → ℕ}
    (hf : ∀ j, f j ≤ N) (ht : 0 ≤ t) (hz : ∀ i, ‖z i‖ ≤ t) (hs : (N:ℝ)*t ≤ 1/2) :
    Packed Q (vary z f A) a (b+(a+b)*(2*(N*t))) := by
  have he := h.full.difference hf ht hz hs
  obtain ⟨P,R,hp,hr,rfl⟩ := h
  exact ⟨_,_,hp,hr.add he,by abel⟩

omit [DecidableEq n] in
theorem plane (hq : Q v) (hu : length u ≤ a) (hv : length v ≤ b)
    {z w : n → ℂ} {f g : n → ℕ} (hf : ∀ j, f j ≤ N) (hg : ∀ j, g j ≤ N)
    (ht : 0 ≤ t) (hz : ∀ i, ‖z i‖ ≤ t) (hw : ∀ i, ‖w i‖ ≤ t)
    (hs : (N:ℝ)*t ≤ 1/2) :
    Packed Q (vary w g (vary z f (rankTerm u v))) (a*b) (6*(N*t)*(a*b)) := by
  have ha := (length_nonneg u).trans hu
  have hb := (length_nonneg v).trans hv
  have hj : Packed Q (rankTerm u v) (a*b) 0 :=
    ⟨_,_,(Leading.single u v hq).raise (mul_le_mul hu hv (length_nonneg _) ha),
      Nuclear.zero,(add_zero _).symm⟩
  apply ((hj.modulated hf ht hz hs).modulated hg ht hw hs).raise le_rfl
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ)*t*(a*b))]

end Packed

end Soft
end Kitaev
