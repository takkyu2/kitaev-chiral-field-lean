module

public import Chiral.StateLimit

/-!
# Massless periodic spin states at every admissible Dirac momentum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

open Grid Majorana
variable {L : ℕ} [NeZero L] {x y : ℝ} {g : Gauge L}

theorem root_nontrivial {m : ℕ} (hm : 0 < m) (hl : m < L) :
    root (m : ZMod L) ≠ 1 := by
  intro h
  rw [← root_zero (L := L)] at h
  have he := ZMod.injective_stdAddChar h
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hl,ZMod.val_zero] at hv
  omega

theorem sixth (h6 : 6 ∣ L) :
    ∃ i : ZMod L, root i + root (-i) = 1 := by
  obtain ⟨m,hm⟩ := h6
  have hn := NeZero.pos L
  let i : ZMod L := m
  have he (k : ℕ) : root i ^ k = root ((k*m:ℕ):ZMod L) := by rw [root_pow,Nat.cast_mul]
  have h₆ : (root i^3)^2 = 1 := by
    rw [← pow_mul,he,show 3*2*m = L by omega,ZMod.natCast_self,root_zero]
  have h₃ : root i^3 = -1 := (sq_eq_one_iff.mp h₆).resolve_left (by
    rw [he]; exact root_nontrivial (by omega) (by omega))
  have h₂ : root i ≠ -1 := by
    intro h
    have hf := he 2
    rw [h,neg_sq,one_pow] at hf
    exact root_nontrivial (by omega : 0 < 2*m) (by omega : 2*m < L) hf.symm
  have hq : root i^2 - root i + 1 = 0 := by
    apply (mul_eq_zero.mp (show (root i+1)*(root i^2-root i+1) = 0 by
      linear_combination h₃)).resolve_left
    exact fun h => h₂ (eq_neg_of_add_eq_zero_left h)
  have hr : root i * root (-i) = 1 := by rw [← root_add,add_neg_cancel,root_zero]
  refine ⟨i,?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hr.trans_ne one_ne_zero))
  linear_combination hq + hr

theorem periodic_node (h6 : 6 ∣ L) (hp : periodic g) : ∃ i, bandHalf g 1 1 0 i = 0 := by
  obtain ⟨i,hi⟩ := sixth h6
  have he : f 1 1 (eigenphase g false i) (eigenphase g true (-i)) = 0 := by
    simp only [eigenphase,Paths.twist,ite_eq_left hp.1,ite_eq_left hp.2,f,
      Complex.ofReal_one,one_mul,neg_one_mul]
    linear_combination -hi
  exact ⟨(i,-i),by simp [bandHalf,delta,deltaSq,he]⟩

theorem loop_cont (g : Gauge L) (x y : ℝ) :
    Continuous (loopEnergy g x y) := by
  have hh : Continuous (matrix g x y) := by unfold matrix Matter.generator; fun_prop
  have he : Continuous (fun t => magnitude (matrix g x y t)) :=
    CFC.continuousOn_sqrt.comp_continuous (hh.star.mul hh) fun t => star_mul_self_nonneg (matrix g x y t)
  have ht : Continuous (fun t => trace (magnitude (matrix g x y t))) :=
    ((Matrix.traceLinearMap (Pin L) ℂ ℂ).continuous_of_finiteDimensional).comp he
  exact (Complex.continuous_re.comp ht).neg.div_const 2

theorem grid_state (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (ha : Live g) (hx : Near x) (hy : Near y) (i : Cell L) :
    ∃ P, IsStarProjection P ∧ P ≠ 0 ∧ sector g * P = P ∧
      exactH L x y 0 * P = (loopEnergy g x y 0 + 2 * bandHalf g x y 0 i) • P := by
  have hc : Continuous (exactH L x y) := by unfold exactH spinH; fun_prop
  have he : Continuous (fun t => loopEnergy g x y t + 2 * bandHalf g x y t i) := by
    refine (loop_cont g x y).add (continuous_const.mul ?_)
    unfold bandHalf delta deltaSq
    fun_prop
  obtain ⟨V,hz,hn,hv⟩ := limit_vector hc he (sector g)
    (fun t ht => one_spin_mode hL hl hg hp ha hx hy ht.ne' i)
  exact nonzero_projection (sector g) hz hn hv

end Frequency
end Kitaev
