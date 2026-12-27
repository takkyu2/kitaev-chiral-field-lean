module

public import Chiral.PlaneCAR

/-!
# Annihilation of an arbitrary kinetic vacuum and counting the omitted grid modes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

variable {T X R : Op d}

theorem kills (ht : 0 ≤ T) (hr : T*R = 0) {e : ℝ} (he : 0 < e)
    (hx : action T X = (e:ℂ) • X) : star X * R = 0 := by
  have ha := action_star (show star T = T from ht.isSelfAdjoint) X
  rw [hx,star_smul,show star (e:ℂ) = (e:ℂ) by simp,action_eq] at ha
  have hu := (Coupled.inverse_control he (show e • (1:Op d) ≤ T + e • (1:Op d)
    from le_add_of_nonneg_left ht)).1.isUnit
  apply hu.mul_right_inj.mp
  rw [mul_zero,add_mul,Matrix.smul_mul,one_mul,← mul_assoc,sub_eq_iff_eq_add.mp ha,
    add_mul,neg_mul,Matrix.smul_mul,mul_assoc,hr,mul_zero,add_zero,Complex.coe_smul,
    neg_add_cancel]

theorem drop_vac (hu : Legs U) (hf : Silent i f) {e : ℝ}
    (ht : 0 ≤ free U e) (hr : free U e * R = 0) (a : Axis) (k : Cell L) :
    star (create U f i a k) * R = 0 := by
  by_cases hk : amplitude k = 0
  · simp [create,hk]
  exact kills ht hr (energy_pos hk) (create_action hu hf e a k)

def nodes (L : ℕ) [NeZero L] := Finset.univ.filter fun k : Cell L => amplitude k = 0

theorem nodes_le (L : ℕ) [NeZero L] : (nodes L).card ≤ 2 := by
  classical
  have hn := Bloch.near_one
  let F (k : Cell L) := (root k.1,root k.2)
  have hh : Function.Injective F := by
    intro j k he
    exact Prod.ext (ZMod.injective_stdAddChar (congrArg Prod.fst he))
      (ZMod.injective_stdAddChar (congrArg Prod.snd he))
  have hs : (nodes L).image F ⊆ {Bloch.posNode 1 1,Bloch.negNode 1 1} := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    have hz := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact Bloch.node_cases hn hn (norm_root _) (norm_root _) (by simpa [amplitude,Bloch.f] using hz)
  rw [← Finset.card_image_of_injective _ hh]
  exact (Finset.card_le_card hs).trans Finset.card_le_two

theorem remove_nodes [Nonempty d] (hu : Legs U) (hf : Silent i f) (a : Axis) (b : Bool)
    (F : Cell L → Op d) (h₀ : ∀ k, amplitude k = 0 → F k = 0)
    (h₁ : ∀ k, amplitude k ≠ 0 → F k = spinMode U f i a b k) :
    ‖localLeg U f i a b 0 - (L:ℂ)⁻¹ • ∑ k, F k‖ ≤ 4/L := by
  have ht : (∑ k, spinMode U f i a b k) - (∑ k, F k) =
      ∑ k ∈ nodes L, spinMode U f i a b k := by
    rw [← Finset.sum_sub_distrib,nodes,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split
    next hk => rw [h₀ k hk,sub_zero]
    next hk => rw [h₁ k hk,sub_self]
  have hm := (norm_sum_le (nodes L) (spinMode U f i a b)).trans
    (Finset.sum_le_card_nsmul _ _ 2 fun k _ => mode_norm hu hf a b k)
  rw [nsmul_eq_mul] at hm
  have hn : ((nodes L).card:ℝ) ≤ 2 := by exact_mod_cast nodes_le L
  have he := transform_zero a (localLeg U f i a b)
  rw [← he,← smul_sub,show transform a (localLeg U f i a b) = spinMode U f i a b from rfl,
    ht,norm_smul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Bath

end Defect
end Kitaev
