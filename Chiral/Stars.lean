module

public import Chiral.StarCenter

/-!
# An exact sum over stars with all eight endpoint assignments
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

variable {a b c : Axis} {R : Obs L}

def ends (i : Site L) (a : Axis) : Obs L := σ i a + σ (nbr i a) a

def edgeField (a : Axis) (r : Cell L) : Obs L := ends (r,false) a

theorem edge_center (i : Site L) (a : Axis) : edgeField a (foot i a) = ends i a := by
  obtain ⟨r,s⟩ := i
  cases s
  · rfl
  simp [edgeField,ends,foot,nbr,add_comm]

theorem edge_sum (a : Axis) : component L a = ∑ r, edgeField a r := by
  have hh := Equiv.sum_comp (Equiv.addRight (offset L a)) (fun r => σ (r,true) a)
  simp only [Equiv.coe_addRight] at hh
  rw [component,Fintype.sum_prod_type (fun i : Site L => σ i a)]
  simp only [Fintype.sum_bool,edgeField,ends,nbr,Bool.false_eq_true,ite_false,
    Finset.sum_add_distrib,hh,add_comm]

theorem ends_right (i : Site L) (a : Axis) : ends i a = σ i a * (1+arm i a) := by
  rw [ends,arm,mul_add,mul_one,← mul_assoc,σ_sq,one_mul]

theorem ends_left (i : Site L) (a : Axis) : ends i a = (1+arm i a) * σ i a := by
  rw [ends_right,mul_add,add_mul,one_mul,mul_one,arm,mul_assoc,
    (σ_commute (nbr_ne _ _) _ _).eq,← mul_assoc]

theorem edge_cross (a : Axis) (m : Cell L → Bit) (r : Cell L) :
    Cross (edgeField a r) (mask m) (edgeGrade m a r) := by
  rw [edgeField,ends_right]
  exact (spin_mask m (r,false) a).mul_left_comm
    ((Commute.one_left _).add_left (mask_comm (arm_W _ _) _))

theorem second_local (hL : 2 < L) (hr : ∀ s, Commute R (W s)) (a : Axis) :
    second (flat L) R (component L a) (component L a) =
      ∑ r, second (flat L) R (edgeField a r) (edgeField a r) := by
  have he (r s : Cell L) (h : r ≠ s) :
      second (flat L) R (edgeField a r) (edgeField a s) = 0 := by
    by_contra ht
    apply h
    apply same_edge (a := a) hL
    intro m
    by_contra hn
    have hu : edgeGrade m a r + edgeGrade m a s = 1 :=
      (by decide : ∀ z : Bit, z ≠ 0 → z = 1) _ hn
    exact ht (second_kill (mask_comm hr _) (edge_cross _ _ _) (edge_cross _ _ _) hu)
  rw [edge_sum]
  simp only [second,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · intro r _ hh
    exact he r s hh
  simp

theorem supported (hL : 2 < L) (hr : ∀ s, Commute R (W s)) (hd : distinct a b c)
    {r s t : Cell L}
    (ht : cubic (flat L) R (edgeField a r) (edgeField b s) (edgeField c t) ≠ 0) :
    ∃ i : Site L, foot i a = r ∧ foot i b = s ∧ foot i c = t := by
  apply center hL hd
  intro m
  by_contra hn
  have hu : edgeGrade m a r + edgeGrade m b s + edgeGrade m c t = 1 :=
    (by decide : ∀ z : Bit, z ≠ 0 → z = 1) _ hn
  exact ht (cubic_kill (mask_comm hr _) (edge_cross _ _ _) (edge_cross _ _ _)
    (edge_cross _ _ _) hu)

theorem cubic_local (hL : 2 < L) (hr : ∀ s, Commute R (W s)) (hd : distinct a b c) :
    cubic (flat L) R (component L a) (component L b) (component L c) =
      ∑ i, cubic (flat L) R (ends i a) (ends i b) (ends i c) := by
  let f : Site L → Cell L × Cell L × Cell L := fun i => (foot i c,foot i b,foot i a)
  let g : Cell L × Cell L × Cell L → Obs L :=
    fun p => cubic (flat L) R (edgeField a p.2.2) (edgeField b p.2.1) (edgeField c p.1)
  have hf : Function.Injective f := by
    intro i j hi
    have hh := Prod.mk.inj (Prod.mk.inj hi).2
    exact foot_unique hL.le (of_decide_eq_true hd).1 hh.2 hh.1
  have he : cubic (flat L) R (component L a) (component L b) (component L c) = ∑ p, g p := by
    rw [Fintype.sum_prod_type]
    simp only [g,Fintype.sum_prod_type (α₁ := Cell L) (α₂ := Cell L),
      edge_sum,cubic,Finset.mul_sum,Finset.sum_mul]
  rw [he]
  symm
  apply Fintype.sum_of_injective f hf
  · rintro ⟨t,s,r⟩ hn
    by_contra ht
    obtain ⟨i,hu,hv,hw⟩ := supported hL hr hd ht
    exact hn ⟨i,Prod.ext hw (Prod.ext hv hu)⟩
  intro i
  simp only [f,g,edge_center]

theorem tri_local (hL : 2 < L) (hr : ∀ s, Commute R (W s)) :
    tri R = ∑ i, six (fun a b c => cubic (flat L) R (ends i a) (ends i b) (ends i c)) := by
  unfold tri six
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  split
  next hd => simpa only [ite_eq_left hd] using cubic_local hL hr hd
  next => simp only [Finset.sum_const_zero]

end Coupled
end Kitaev
