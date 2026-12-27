module

public import Chiral.RunTaylor
public import Chiral.Travel

/-!
# A product of two truncated flows compared on an interior ball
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

theorem Travel.poly (h : Travel p r w a A B) (he : ‖E‖ ≤ 1) (hf : ‖F‖ ≤ 1)
    (hl : s+m*w ≤ r) (ht : |t| ≤ 2) :
    ‖pad p s * (polyOp (phaseCoef t) m A * E-polyOp (phaseCoef t) m B * F)‖ ≤
      9*(3*m*a + ‖pad p (s+m*w) * (E-F)‖) := by
  simp only [polyOp,Finset.sum_mul,Matrix.smul_mul,← Finset.sum_sub_distrib,← smul_sub,
    Finset.mul_sum,Matrix.mul_smul]
  have := h.nn
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (phaseCoef_sum ht m)
    (by positivity : 0 ≤ 3*m*a + ‖pad p (s+m*w)*(E-F)‖))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hm := (Finset.mem_range.mp hj).le
  have hu := Nat.add_le_add_left (Nat.mul_le_mul_right w hm) s
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (h.iterate he hf (hu.trans hl)).trans
  exact add_le_add (by gcongr) (pad_limit p hu _)

def waveCost (a : ℝ) (m k : ℕ) := 4*(60/(m:ℝ))^k + 27*m*a

theorem Travel.run (h : Travel p r w a A B) (ha : star A = A) (hb : star B = B)
    (he : ‖E‖ ≤ 1) (hf : ‖F‖ ≤ 1) (hl : s+m*w ≤ r) (ht : |t| ≤ 2)
    (hm : 60 ≤ m) (hk : k ≤ m) :
    ‖pad p s * (phaseRun A t * E-phaseRun B t * F)‖ ≤
      waveCost a m k + 9*‖pad p (s+m*w) * (E-F)‖ := by
  have aux (Z Y : Op (Pin L)) (hz : star Z = Z) (hx : ‖Z‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
      ‖pad p s * ((phaseRun Z t-polyOp (phaseCoef t) m Z)*Y)‖ ≤ 2*(60/(m:ℝ))^k :=
    (contract_left (Swap.proj_norm (pad_proj p s)) _).trans
      ((contract_right hy _).trans (phaseRun_approx hz hx ht hm hk))
  let G : Op (Pin L) → Op (Pin L) := polyOp (phaseCoef t) m
  have heq : pad p s * (phaseRun A t * E-phaseRun B t * F) =
      pad p s * ((phaseRun A t-G A)*E) + pad p s * (G A * E-G B * F) -
      pad p s * ((phaseRun B t-G B)*F) := by noncomm_ring
  rw [heq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add (aux A E ha h.src he) (h.poly he hf hl ht))) (aux B F hb h.dst hf)).trans_eq
  unfold waveCost
  ring

theorem Travel.twice (h : Travel p r w a A B) (q : Travel p r w b E F)
    (ha : star A = A) (hb : star B = B) (he : star E = E) (hf : star F = F)
    (hl : s+m*w+m*w ≤ r) (ht : |t| ≤ 2) (hm : 60 ≤ m) (hk : k ≤ m) :
    ‖pad p s * (phaseRun A t * phaseRun E t-phaseRun B t * phaseRun F t)‖ ≤
      waveCost a m k + 9*waveCost b m k := by
  have he' : ‖phaseRun E t‖ ≤ 1 := (unit_norm (phaseRun_unit he _)).le
  have hf' : ‖phaseRun F t‖ ≤ 1 := (unit_norm (phaseRun_unit hf _)).le
  have hv := q.run he hf (E := 1) (F := 1) norm_one.le norm_one.le hl ht hm hk
  rw [mul_one,mul_one,sub_self,mul_zero,norm_zero,mul_zero,add_zero] at hv
  apply (h.run ha hb he' hf' (s := s) (m := m) (by omega) ht hm hk).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by norm_num))

end Shell
end Kitaev
