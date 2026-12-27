module

public import Chiral.Reduction

/-!
# Control of the exceptional columns separately from the two nodal directions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

variable {Q : (n → ℂ) → Prop} {I : Finset n} {a b c r s m : ℝ}

inductive Leading (Q : (n → ℂ) → Prop) : Op n → ℝ → Prop
  | zero : Leading Q 0 0
  | single (u v : n → ℂ) : Q v → Leading Q (rankTerm u v) (length u * length v)
  | add {A B : Op n} {a b : ℝ} : Leading Q A a → Leading Q B b → Leading Q (A+B) (a+b)
  | raise {A : Op n} {a b : ℝ} : Leading Q A a → a ≤ b → Leading Q A b

omit [DecidableEq n] in
theorem Leading.cost (h : Leading Q B b) : Nuclear B b := by
  induction h with
  | zero => exact .zero
  | single u v _ => exact .single u v
  | add _ _ ha hb => exact ha.add hb
  | raise _ he ha => exact ha.raise he

omit [DecidableEq n] in
theorem Leading.sum {α : Type} {s : Finset α} {f : α → Op n} {g : α → ℝ}
    (h : ∀ i ∈ s, Leading Q (f i) (g i)) : Leading Q (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Leading.pairing_le [Nonempty d] (h : Leading Q B b) (hd : Legs D)
    (ha : 0 ≤ a) {f : n → Op d} (hf : ∀ v, Q v → ‖evalRow f v‖ ≤ a * length v) :
    ‖pairing f D B‖ ≤ 2*b*a := by
  induction h with
  | zero => simp [pairing,Majorana.row]
  | single u v hv =>
    rw [pairing_single]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hf v hv) (eval_norm hd u) (norm_nonneg _)
      (mul_nonneg ha (length_nonneg _))).trans_eq (by ring))
  | add _ _ ha hb =>
    rw [pairing_add]
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  | raise _ he hh => exact hh.trans (by gcongr)

theorem rotor_split [Nonempty d] (hg : Graded C J) (hx : Cross J X e)
    (hb : Leading Q B b) (hr : Nuclear E r) (ha : 0 ≤ a) (hc : 0 ≤ c) {f : n → Op d}
    (hf : ∀ v, Q v → ‖evalRow f v‖ ≤ a * length v) (hk : ∀ v, ‖evalRow f v‖ ≤ c*length v)
    (he : ∀ i, grad (C i) e X = row f (B+E) i) :
    ‖rotor (first C) (second C J) * left X - left X * rotor (first C) (second C J)‖ ≤ b*a+r*c := by
  let g := fun i => left (f i)
  have hv (v : n → ℂ) : ‖evalRow g v‖ ≤ ‖evalRow f v‖ := by
    have hh : evalRow g v = left (evalRow f v) := by simp only [evalRow,map_sum,map_smul,g]
    rw [hh]
    exact NonUnitalStarAlgHom.norm_apply_le left _
  have ht (i : n) : left (row f (B+E) i) = row g (B+E) i := by simp only [Majorana.row,map_sum,map_smul,g]
  rw [rotor,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib]
  simp only [rotor_single hx,he,ht,← Finset.smul_sum]
  rw [norm_smul,norm_smul,unit_sign,one_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  change 2⁻¹ * ‖pairing g (second C J) (B+E)‖ ≤ _
  rw [pairing_add]
  have hd : Legs (second C J) := pair_legs hg.tensor.swap
  have h₁ := hb.pairing_le hd ha (fun v hq => (hv v).trans (hf v hq))
  have h₂ := hr.pairing_le hd hc (fun v => (hv v).trans (hk v))
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq (by ring)

end Soft
end Kitaev
