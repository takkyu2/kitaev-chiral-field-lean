module

public import Chiral.SweepResidual
public import Chiral.PolyChart

/-!
# Finite propagation estimates for products of approximate contractions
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

theorem pad_order (p : Cell L) (h : s ≤ r) : pad p s * pad p r = pad p s := by
  rw [pad,pad,rd_mul]
  congr 1
  funext i
  unfold near
  split
  next hi => rw [ite_eq_left_iff.mpr (by intro hn; exact (hn (hi.trans h)).elim),mul_one]
  rw [zero_mul]

theorem pad_limit (p : Cell L) (h : s ≤ r) (A : Op (Pin L)) :
    ‖pad p s * A‖ ≤ ‖pad p r * A‖ := by
  have he := contract_left (Swap.proj_norm (pad_proj p s)) (pad p r * A)
  rwa [← mul_assoc,pad_order p h] at he

/-- On every starting ball fitting under r, the transfer has small error
and small norm outside a collar of thickness w. -/
structure Travel (p : Cell L) (r w : ℕ) (a : ℝ) (A B : Op (Pin L)) : Prop where
  nn : 0 ≤ a
  src : ‖A‖ ≤ 1
  dst : ‖B‖ ≤ 1
  near : ∀ l, l+w ≤ r → ‖pad p l * (A-B)‖ ≤ a
  far : ∀ l, l+w ≤ r → ‖pad p l * A * (1-pad p (l+w))‖ ≤ a

theorem bridge (hz : ‖A‖ ≤ 1) (hx : ‖E‖ ≤ 1) (hy : ‖F‖ ≤ 1)
    (h : ‖pad p s * (A-B)‖ ≤ a)
    (hk : ‖pad p s * A * (1-pad p l)‖ ≤ b) :
    ‖pad p s * (A*E-B*F)‖ ≤ a + 2*b + ‖pad p l * (E-F)‖ := by
  have he : pad p s * (A*E-B*F) = pad p s * (A-B)*F +
      pad p s * A * (1-pad p l) * (E-F) + pad p s*A*(pad p l*(E-F)) := by noncomm_ring
  have hv := (contract_right hy _).trans h
  have hh := (norm_mul_le _ (E-F)).trans (mul_le_mul hk (norm_sub_le E F)
    (norm_nonneg _) ((norm_nonneg _).trans hk))
  have hc := (contract_left (show ‖pad p s * A‖ ≤ 1 from
    (contract_left (Swap.proj_norm (pad_proj p s)) _).trans hz) (pad p l*(E-F)))
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hc
  apply (norm_add_le _ _).trans
  apply add_le_add hv
  have := (norm_nonneg _).trans hk
  exact hh.trans (by rw [mul_comm (2:ℝ)]; gcongr; linarith)

theorem Travel.iterate (h : Travel p r w a A B) (he : ‖E‖ ≤ 1) (hf : ‖F‖ ≤ 1)
    (hl : s+j*w ≤ r) :
    ‖pad p s * (A^j*E-B^j*F)‖ ≤ 3*j*a + ‖pad p (s+j*w) * (E-F)‖ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at hl
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc B]
    have ha := (norm_pow_le A j).trans (pow_le_one₀ (norm_nonneg _) h.src)
    have hb := (norm_pow_le B j).trans (pow_le_one₀ (norm_nonneg _) h.dst)
    apply (bridge h.src ((contract_left ha _).trans he) ((contract_left hb _).trans hf)
      (h.near s (by omega)) (h.far s (by omega))).trans
    have hh := ih (s := s+w) (by omega)
    rw [Nat.succ_mul,show s+(j*w+w) = s+w+j*w by omega,Nat.cast_succ]
    linarith only [hh]

end Shell
end Kitaev
