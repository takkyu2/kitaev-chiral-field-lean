module

public import Chiral.Travel

/-!
# Locality of products and spatial compressions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {s r l m j w k : ℕ}
variable {A B E F : Op (Pin L)} {a b t : ℝ}

theorem Travel.mono (h : Travel p r w a A B) (hab : a ≤ b) : Travel p r w b A B :=
  ⟨h.nn.trans hab,h.src,h.dst,fun _ hl => (h.near _ hl).trans hab,
    fun _ hl => (h.far _ hl).trans hab⟩

theorem Travel.cut (p : Cell L) (r : ℕ) : Travel p r 0 0 (Shell.pad p r) 1 := by
  refine ⟨le_rfl,Swap.proj_norm (pad_proj _ _),norm_one.le,?_,?_⟩
  · intro l hl
    rw [mul_sub,pad_order p (show l ≤ r from hl),mul_one,sub_self,norm_zero]
  intro l hl
  rw [pad_order p (show l ≤ r from hl),Nat.add_zero,mul_sub,mul_one,pad_order p le_rfl,sub_self,norm_zero]

theorem Travel.identity (p : Cell L) (r w : ℕ) : Travel p r w 0 1 1 := by
  refine ⟨le_rfl,norm_one.le,norm_one.le,by simp,?_⟩
  intro l hl
  rw [mul_one,mul_sub,mul_one,pad_order p (Nat.le_add_right _ _),sub_self,norm_zero]

theorem Travel.mul {v : ℕ} (h : Travel p r w a A B) (q : Travel p r v b E F) :
    Travel p r (w+v) (3*a+b) (A*E) (B*F) := by
  have ha := h.nn
  have hb := q.nn
  refine ⟨by positivity,(contract_left h.src _).trans q.src,(contract_left h.dst _).trans q.dst,?_,?_⟩
  · intro l hl
    apply (bridge h.src q.src q.dst (h.near l (by omega)) (h.far l (by omega))).trans
    rw [← add_assoc] at hl
    linarith only [q.near _ hl]
  intro l hl
  rw [← add_assoc] at hl
  let Z := 1-pad p (l+w+v)
  have heq : pad p l * (A*E) * Z =
      pad p l*A*(1-pad p (l+w))*(E*Z) + pad p l*A*(pad p (l+w)*E*Z) := by noncomm_ring
  rw [← add_assoc l w v]
  change ‖pad p l * (A*E) * Z‖ ≤ _
  rw [heq]
  have hv : ‖E*Z‖ ≤ 1 := (contract_right (Swap.proj_norm (pad_proj _ _).one_sub) _).trans q.src
  have hc : ‖pad p l*A‖ ≤ 1 := (contract_right h.src _).trans (Swap.proj_norm (pad_proj _ _))
  exact (norm_add_le _ _).trans ((add_le_add ((contract_right hv _).trans (h.far _ (by omega)))
    ((contract_left hc _).trans (q.far _ hl))).trans (by linarith))

theorem Travel.plus (h : Travel p r w a A B) (q : Travel p r w b E F)
    (hc : ‖A+E‖ ≤ 1) (hd : ‖B+F‖ ≤ 1) :
    Travel p r w (a+b) (A+E) (B+F) := by
  refine ⟨add_nonneg h.nn q.nn,hc,hd,?_,?_⟩
  · intro l hl
    rw [add_sub_add_comm,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h.near l hl) (q.near l hl))
  intro l hl
  rw [mul_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.far l hl) (q.far l hl))

theorem Travel.neg (h : Travel p r w a A B) : Travel p r w a (-A) (-B) := by
  refine ⟨h.nn,by rw [norm_neg]; exact h.src,by rw [norm_neg]; exact h.dst,?_,?_⟩
  · intro l hl
    rw [← neg_sub',mul_neg,norm_neg]
    exact h.near l hl
  intro l hl
  rw [mul_neg,neg_mul,norm_neg]
  exact h.far l hl

end Shell
end Kitaev
