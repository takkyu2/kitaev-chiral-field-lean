module

public import Chiral.MixFlow
public import Chiral.PinchEven
public import Chiral.HighRows

/-!
# From a single compressed one-particle propagator estimate to the physical rotation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y V W J : Op d} {e : Bit} {I : Finset n}

variable {A B : Op n} {a : ℝ}

omit [Fintype n] [DecidableEq n] in
theorem pair_legs (h : Pair C D) : Legs C := by
  refine ⟨fun i => (h.left i).unit,fun i j hij => ?_⟩
  rw [(h.left i).herm.star_eq,(h.left j).herm.star_eq,h.first i j hij]

theorem spinor_norm [Nonempty d] (h : Pair C D) (A : Op n) (i : n) :
    ‖row (spinor C D) A i‖ ≤ 4*‖A‖ := by
  have he : row (spinor C D) A i = row C A i + Complex.I • row D A i := by
    simp only [Majorana.row,spinor,smul_add,Finset.sum_add_distrib,Finset.smul_sum,
      smul_comm _ Complex.I]
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  linarith only [row_norm (pair_legs h) A i,row_norm (pair_legs h.swap) A i]

omit [Fintype n] [DecidableEq n] in
theorem spinor_re (h : Pair C D) (i : n) :
    spinor C D i + star (spinor C D i) = (2:ℝ) • C i := by
  rw [spinor,star_add,star_smul,(h.left i).herm.star_eq,(h.right i).herm.star_eq,
    Complex.star_def,Complex.conj_I,neg_smul,two_smul]
  abel

omit [Fintype n] [DecidableEq n] in
theorem spinor_dist (h : Pair C D) (i : n) (V W : Op d) :
    ‖dress V (C i)-dress W (C i)‖ ≤ ‖dress V (spinor C D i)-dress W (spinor C D i)‖ := by
  let Z := dress V (spinor C D i)-dress W (spinor C D i)
  have he : (2:ℝ) • (dress V (C i)-dress W (C i)) = Z+star Z := by
    unfold Z
    rw [star_sub,sub_add_sub_comm,Matter.dress_star,Matter.dress_star,← dress_add,← dress_add,
      spinor_re h,dress_smul,dress_smul,smul_sub]
  have hv := (norm_add_le Z (star Z))
  rw [← he,norm_smul,norm_star,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hv
  change _ ≤ ‖Z‖
  linarith

theorem mix_twice (h : Pair C D) (ha : star A = A) (hs : Aᵀ = A)
    (hb : star B = B) (ht : Bᵀ = B) (t : ℝ) (i : n) :
    dress (flow (mix C D B) t * flow (mix C D A) t) (spinor C D i) =
      row (spinor C D) (phaseRun A t * phaseRun B t) i := by
  have he := mix_flow_row h ha hs t 1 i
  have hu : row (spinor C D) 1 i = spinor C D i := by simp [Majorana.row,Matrix.one_apply,ite_smul]
  rw [hu,one_mul] at he
  rw [dress_chain,he,mix_flow_row h hb ht]

theorem mix_all (h : Pair C D) (t : ℝ) (i : n) :
    dress (flow (rotor C D) t) (spinor C D i) =
      row (spinor C D) (phaseRun 1 t) i := by
  have he := mix_flow_row h (star_one _) (transpose_one) t 1 i
  have hu : row (spinor C D) 1 i = spinor C D i := by simp [Majorana.row,Matrix.one_apply,ite_smul]
  rwa [hu,mix_one,one_mul] at he

variable {L : ℕ} [NeZero L] {p : Cell L} {s : ℕ}

def pins (p : Cell L) (s : ℕ) := (Propagation.cells p s).disjSum (Propagation.cells p s)

theorem mem_pins (i : Pin L) : i ∈ pins p s ↔ rad p (Patch.cell i) ≤ s := by
  cases i <;> simp [pins,Patch.cell]

theorem card_pins (p : Cell L) (s : ℕ) : ((pins p s).card:ℝ) ≤ 2*area s := by
  rw [pins,Finset.card_disjSum,← two_mul,area]
  exact_mod_cast Nat.mul_le_mul_left 2 (Propagation.cells_card p s)

theorem local_mix [Nonempty d] {C D : Pin L → Op d} {A B : Op (Pin L)}
    (h : Pair C D) (ha : star A = A) (hs : Aᵀ = A)
    (hb : star B = B) (ht : Bᵀ = B) (t : ℝ)
    (he : ‖pad p s * (phaseRun A t * phaseRun B t - phaseRun 1 t)‖ ≤ a)
    (hx : Piece C D (pins p s) 0 X) :
    ‖dress (flow (mix C D B) t * flow (mix C D A) t) X - dress (flow (rotor C D) t) X‖ ≤
      (pins p s).card*(4*a)*‖X‖ := by
  apply compare_even h ((unitary _).mul_mem (flow_unit (mix_star h hb ht) t)
    (flow_unit (mix_star h ha hs) t)) (flow_unit h.skew t) _ _ hx
  · rw [flow_star h.skew,← mix_one]
    exact ((mix_even C D 1).exp _).mul
      (((mix_even C D B).exp _).mul ((mix_even C D A).exp _))
  intro i hi
  apply (spinor_dist h i _ _).trans
  rw [mix_twice h ha hs hb ht,mix_all h]
  let Z := phaseRun A t * phaseRun B t - phaseRun 1 t
  have hv := spinor_norm h (pad p s * Z) i
  rw [row_local _ _ ((mem_pins _).mp hi)] at hv
  have hu := hv.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  simpa only [Z,Majorana.row,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib] using hu

end Shell
end Kitaev
