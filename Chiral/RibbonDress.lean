module

public import Chiral.RibbonSupport

/-!
# Localizing transported strip operators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Pauli Continuation Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {U : Obs L} {C : ℕ → ℝ}

theorem Supported.distant (h : Supported a p r X) (hx : ‖X‖ ≤ 1)
    (hu : U ∈ unitary (Obs L)) (hd : LocalMap (Star.star U) C) (i : Index (Site L))
    (hi : r+s < width a p i.1.1) (n : ℕ) :
    ‖bracket (gen i) (dress U X)‖ * ((s:ℝ)+1)^n ≤ 2 * C n := by
  obtain ⟨Y,hY,_,he⟩ := hd i.1 0 s n (gen i) (Local.single i.1 _ (by simp))
  simp only [Nat.cast_zero,zero_add,one_pow,gen_norm,mul_one] at hY he
  have hh : bracket (gen i) (dress U X) = dress U (bracket (dress (Star.star U) (gen i)-Y) X) := by
    rw [bracket,bracket,sub_mul,mul_sub,(h.local_comm hY hi).eq,sub_sub_sub_cancel_right,
      dress_sub,dress_mul hu,dress_mul hu,dress_cancel hu]
  rw [hh,norm_dress hu]
  refine (mul_le_mul_of_nonneg_right ((bracket_le _ _).trans
    (mul_le_of_le_one_right (by positivity) hx)) (by positivity : 0 ≤ ((s:ℝ)+1)^n)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem Supported.dressed (h : Supported a p r X) (ha : X.IsHermitian) (hx : ‖X‖ ≤ 1)
    (hu : U ∈ unitary (Obs L)) (hd : LocalMap (Star.star U) C)
    (hc : ∀ n, 0 ≤ C n) (s : ℕ) :
    ∃ Y : Obs L, Supported a p (r+s) Y ∧ Y.IsHermitian ∧ ‖Y‖ ≤ 1 ∧
      ∀ n : ℕ, ‖dress U X-Y‖ * ((s:ℝ)+1)^n ≤ 4 * (L:ℝ)^2 * C n := by
  let T : Finset (Index (Site L)) := (strip a p (r+s))ᶜ ×ˢ Finset.univ
  obtain ⟨Y,hg,hn,he,_,hy⟩ := partial_average T (dress U X)
  rw [norm_dress hu] at hn
  refine ⟨Y,?_,hy (dress_herm U ha),hn.trans hx,fun n => ?_⟩
  · intro i hi
    exact Propagation.all_axes fun b => hg (i,b) (by simp [T,hi])
  have ht : (T.card:ℝ) ≤ 4 * (L:ℝ)^2 := by
    apply (Nat.cast_le.mpr (Finset.card_le_univ T)).trans
    rw [Fintype.card_prod,card_sites,Fintype.card_bool]
    push_cast
    exact le_of_eq (by ring)
  have hh : (∑ i ∈ T, ‖bracket (gen i) (dress U X)‖ * ((s:ℝ)+1)^n) ≤
      (T.card:ℝ) * (2 * C n) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := T) (fun i hi => h.distant hx hu hd i
        (show r+s < width a p i.1.1 by simpa [T] using hi) n)
  rw [← Finset.sum_mul] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num) (hc n)))
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ((s:ℝ)+1)^n)).trans
  linarith only [hb]

end Ribbon
end Kitaev
