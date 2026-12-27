module

public import Chiral.RealSpace
public import Chiral.Spectator

/-!
# A null plane wave intertwines the two real-space hopping forms
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Majorana Coupled
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d]
variable {L : ℕ} [NeZero L] {i j : Site L} {r : Cell L} {a : Axis} {e : ℝ}
variable {U : Site L → Op d} {C : Op d} {f k : Site L → ℝ}

def Null (f : Site L → ℝ) : Prop := ∀ i, ∑ a, f (nbr i a) = 0

omit [NeZero L] in
theorem Null.scale (hf : Null f) (t : ℝ) : Null (t • f) := by
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hf i,mul_zero]

def shiftSite (a : Axis) : Equiv (Site L) (Site L) where
  toFun i := nbr i a
  invFun i := nbr i a
  left_inv i := neighbor_neighbor i a
  right_inv i := neighbor_neighbor i a

omit [Fintype d] [DecidableEq d] in
theorem switch_sum (U : Site L → Op d) (f : Site L → ℝ) (a : Axis) :
    ∑ i, (f i:ℂ) • ((2*Complex.I*signAt i) • U (nbr i a)) =
    ∑ i, (f (nbr i a):ℂ) • ((2*Complex.I*(-signAt i)) • U i) := by
  rw [← Equiv.sum_comp (shiftSite a) (fun i =>
    (f i:ℂ) • ((2*Complex.I*signAt i) • U (nbr i a)))]
  simp only [shiftSite,Equiv.coe_fn_mk,sign_neighbor,neighbor_neighbor]

theorem Null.move (hf : Null f) (h : Legs U) (e : ℝ) :
    waveSum U f * free U e = free (star U) e * waveSum U f := by
  rw [← sub_eq_zero,waveSum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,free_move h,Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [switch_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_smul,← Complex.ofReal_sum,hf i,Complex.ofReal_zero,zero_smul]

theorem Null.even (hf : Null f) (hk : Null k) (h : Legs U) (e : ℝ) :
    Commute (attach (waveSum U f) (waveSum U k)) (free U e) :=
  attach_intertwine (free_star h _) (free_star h.dual _) (hf.move h e) (hk.move h e)

theorem Null.dress (hf : Null f) (hn : ∑ i, (f i)^2 = 1) (h : Legs U) (i : Site L)
    (e : ℝ) :
    star (attach (waveSum U f) (U i)) * free U e * attach (waveSum U f) (U i) =
      star (U i) * free (star U) e * U i := by
  rw [attach,star_smul,Complex.star_def,Complex.conj_I,star_mul,star_star,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul,Complex.I_mul_I,
    neg_neg,one_smul,mul_assoc (star (U i)),hf.move h,← mul_assoc,← mul_assoc (star (U i)),
    mul_assoc _ (waveSum U f),(wave_unit h hn).2,mul_one]

theorem Null.defect (hf : Null f) (hn : ∑ i, (f i)^2 = 1) (hi : f i = 0) (h : Legs U)
    (e : ℝ) :
    let A := attach (waveSum U f) (U i)
    A * free U e * A = free U e + (2:ℂ) • ∑ a, linkAt U i a := by
  have ht := hf.dress hn h i e
  rw [spoke_herm h hi] at ht
  dsimp only
  have hv : free (star U) e * U i = U i * free U e -
      ∑ a, (2 * Complex.I * signAt i) • U (nbr i a) := by
    rw [sub_eq_iff_eq_add.mp (free_move h i e)]; abel
  rw [ht,mul_assoc,hv]
  simp only [mul_sub,← mul_assoc,(h.unit i).1,one_mul,Finset.mul_sum,Matrix.mul_smul,
    linkAt,Finset.smul_sum,smul_smul]
  simp only [neg_mul,mul_neg,neg_smul,Finset.sum_neg_distrib,mul_assoc,sub_eq_add_neg]

end Wick
end Kitaev
