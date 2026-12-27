module

public import Chiral.Compression

/-!
# Finite-range spin correlations for every density matrix in zero flux
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem endpoint_range (u : Bool) (a : Axis) (r : Cell L)
    (hr : r = (endpoints L u a).1 ∨ r = (endpoints L u a).2) :
    (r.1 = 0 ∨ r.1 = 1) ∧ (r.2 = 0 ∨ r.2 = 1) := by
  rcases hr with rfl|rfl <;> cases u <;> fin_cases a <;>
    simp [endpoints,ex,ey,diagStep]

omit [NeZero L] in
theorem near_coord {i j p q : ZMod L} (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (h : i - p = j - q) : ringDist i j ≤ 1 := by
  have hh : i-j = p-q := by rw [sub_eq_sub_iff_sub_eq_sub]; exact h
  have h' : j-i = q-p := by rw [← neg_sub,hh,neg_sub]
  rw [ringDist,hh,h']
  have hv : (1:ZMod L).val ≤ 1 := by
    rw [← Nat.cast_one (R := ZMod L),ZMod.val_natCast]
    exact Nat.mod_le 1 L
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp [min_le_iff,hv]

omit [NeZero L] in
theorem far_endpoint {i j : Site L} (hd : 1 < separation i j) (a b : Axis)
    {p q : Cell L} (hp : p = (endpoints L i.2 a).1 ∨ p = (endpoints L i.2 a).2)
    (hq : q = (endpoints L j.2 b).1 ∨ q = (endpoints L j.2 b).2) :
    i.1-p ≠ j.1-q := by
  intro he
  have h₁ := endpoint_range _ _ _ hp
  have h₂ := endpoint_range _ _ _ hq
  apply hd.not_ge
  exact max_le (near_coord h₁.1 h₂.1 (congrArg Prod.fst he))
    (near_coord h₁.2 h₂.2 (congrArg Prod.snd he))

theorem disjoint_zero (hl : Even L) {i j : Site L} (hd : 1 < separation i j) (a b : Axis) :
    flat L * (σ i a * σ j b) * flat L = 0 := by
  let p := i.1 - (endpoints L i.2 a).1
  let q := i.1 - (endpoints L i.2 a).2
  have hn : p ≠ q := by
    intro he
    have h := linear_charge hl i a (a+1)
    change linearMask hl (a+1) p + linearMask hl (a+1) q = _ at h
    rw [he,bit_pair,ite_eq_right (show a ≠ a+1 by fin_cases a <;> decide)] at h
    exact zero_ne_one h
  have h₁ : charge (δ p) i a = 1 := by
    change δ p p + δ p q = _
    simp [δ,hn]
  have ha := far_endpoint hd a b (Or.inl rfl) (Or.inl rfl)
  have hb := far_endpoint hd a b (Or.inl rfl) (Or.inr rfl)
  have h₂ : charge (δ p) j b = 0 := by simp [charge,δ,p,ha,hb]
  have he := (spin_mask (δ p) i a).mul_left (spin_mask (δ p) j b)
  rw [h₁,h₂,add_zero] at he
  exact mask_kill he

variable {R : Obs L}

theorem mean_zero_flat (hl : Even L) (hs : State R) (hf : flat L * R = R)
    (i : Site L) (a : Axis) : mean R (σ i a) = 0 := by
  rw [← hs.compress (flat_proj L).isSelfAdjoint hf,field_zero hl]
  simp [mean]

theorem far_zero_flat (hl : Even L) (hs : State R) (hf : flat L * R = R)
    {i j : Site L} (hd : 1 < separation i j) (a b : Axis) : connected R i j a b = 0 := by
  rw [connected,mean_zero_flat hl hs hf,zero_mul,sub_zero,
    ← hs.compress (flat_proj L).isSelfAdjoint hf,disjoint_zero hl hd]
  simp [mean]

theorem clustering_flat (hl : Even L) (hs : State R) (hf : flat L * R = R)
    (i j : Site L) (a b : Axis) :
    ‖connected R i j a b‖ ≤ Real.exp (1 - (separation i j:ℝ)) := by
  by_cases hd : 1 < separation i j
  · rw [far_zero_flat hl hs hf hd,norm_zero]
    exact (Real.exp_pos _).le
  rw [connected,mean_zero_flat hl hs hf,zero_mul,sub_zero]
  apply (norm_mean_le hs _).trans
  apply (norm_mul_le _ _).trans
  rw [norm_σ,norm_σ,one_mul,Real.one_le_exp_iff,sub_nonneg]
  exact_mod_cast not_lt.mp hd

end Kitaev
