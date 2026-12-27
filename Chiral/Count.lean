module

public import Chiral.Clifford

/-!
# Integer spectrum of the physical excitation count
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Majorana
open scoped MatrixOrder
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

/-- Orthogonal polarization on the complexification of a real Majorana space. -/
structure Polar (P : Op n) : Prop where
  proj : IsStarProjection P
  comp : Pᵀ = 1 - P

variable {U : n → Op d} {P : Op n} {A B : Op d} {x : d → ℂ} {r : ℝ}

theorem Polar.herm (hp : Polar P) (U : n → Op d) : (form U P).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (by
    change star _ = _
    rw [form_star,show star P = P from hp.proj.isSelfAdjoint])

theorem Polar.pos (hp : Polar P) (U : n → Op d) : 0 ≤ form U P :=
  form_nonneg _ hp.proj.nonneg

theorem Polar.ladder (hp : Polar P) (hu : Legs U) (i : n) :
    row U P i * form U P - form (star U) P * row U P i = row U P i := by
  rw [hu.row_move,hp.comp,mul_sub,mul_sub,mul_one,hp.proj.isIdempotentElem.eq,
    sub_self,sub_zero]

theorem Polar.detect (hp : Polar P) (U : n → Op d) (ha : form U P *ᵥ x ≠ 0) :
    ∃ i, row U P i *ᵥ x ≠ 0 := by
  by_contra! h
  have he : star P * P = P := by
    rw [show star P = P from hp.proj.isSelfAdjoint,hp.proj.isIdempotentElem.eq]
  apply ha
  rw [← he,form_sq]
  simp only [Matrix.smul_mulVec,Matrix.sum_mulVec,← Matrix.mulVec_mulVec,h,
    Matrix.mulVec_zero,Finset.sum_const_zero,smul_zero]

theorem Polar.descend (hp : Polar P) (hu : Legs U)
    (hx : x ≠ 0) (ha : form U P *ᵥ x = r • x) (hr : r ≠ 0) :
    ∃ y : d → ℂ, y ≠ 0 ∧ form (star U) P *ᵥ y = (r-1) • y := by
  obtain ⟨i,hi⟩ := hp.detect U (ha ▸ smul_ne_zero hr hx : form U P *ᵥ x ≠ 0)
  refine ⟨_,hi,?_⟩
  have he := congrArg (fun T : Op d => T *ᵥ x) (hp.ladder hu i)
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,ha,Matrix.mulVec_smul] at he
  rw [sub_smul,one_smul]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm)

omit [DecidableEq d] in
theorem eigen_nonneg (hp : 0 ≤ A) (hx : x ≠ 0) (ha : A *ᵥ x = r • x) : 0 ≤ r := by
  have he := eval_mono hp x
  rw [ha,zero_mulVec,dotProduct_zero,Complex.zero_re,dotProduct_smul,Complex.smul_re,
    smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_left he (mass_pos hx)

theorem Polar.integral_aux (hp : Polar P) (k : ℕ) (hu : Legs U) (hx : x ≠ 0)
    (ha : form U P *ᵥ x = r • x) (hk : r < k) : ∃ a : ℕ, r = a := by
  induction k generalizing U x r with
  | zero =>
    exact False.elim ((not_lt_of_ge (eigen_nonneg (hp.pos U) hx ha)) (by simpa using hk))
  | succ k ih =>
    by_cases hr : r = 0
    · exact ⟨0,by simp [hr]⟩
    obtain ⟨y,hy,he⟩ := hp.descend hu hx ha hr
    obtain ⟨a,ha⟩ := ih hu.dual hy he (by push_cast at hk; linarith)
    exact ⟨a+1,by push_cast; linarith⟩

theorem Polar.integral (hp : Polar P) (hu : Legs U) (hx : x ≠ 0)
    (ha : form U P *ᵥ x = r • x) : ∃ a : ℕ, r = a := by
  obtain ⟨k,hk⟩ := exists_nat_gt r
  exact hp.integral_aux k hu hx ha hk

def Discrete (A : Op d) : Prop :=
  ∀ (x : d → ℂ) (r : ℝ), x ≠ 0 → A *ᵥ x = r • x → ∃ a : ℕ, r = a

theorem Polar.discrete (hp : Polar P) (hu : Legs U) : Discrete (form U P) :=
  fun _ _ => hp.integral hu

theorem Discrete.E (hd : Discrete A) (ha : A.IsHermitian) {k : ℕ} (hk : k < Fintype.card d) :
    ∃ a : ℕ, Kitaev.E A (k+1) = a := by
  obtain ⟨V,hV⟩ := eigenbasis_exists ha
  exact hd _ _ ((WithLp.ofLp_eq_zero 2).ne.mpr (V.orthonormal.ne_zero ⟨k,hk⟩))
    (hV.real_action ⟨k,hk⟩)

theorem nat_path_order {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ a : ℕ, f t = a)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) : f y ≤ f x := by
  obtain ⟨a,ha⟩ := hn x hx
  obtain ⟨b,hb⟩ := hn y hy
  by_contra! h
  have hab : a + 1 ≤ b := by
    rw [ha,hb] at h
    exact Nat.succ_le_of_lt (by exact_mod_cast h)
  have hb' : (a:ℝ) + 1 ≤ b := by exact_mod_cast hab
  obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value hx hy hf
    (show (a:ℝ) + 1/2 ∈ Set.Icc (f x) (f y) from ⟨by linarith,by linarith⟩)
  obtain ⟨c,hc⟩ := hn t ht
  have hca : c < a + 1 := by exact_mod_cast (show (c:ℝ) < (a:ℝ)+1 by linarith)
  have hac : a < c := by exact_mod_cast (show (a:ℝ) < (c:ℝ) by linarith)
  omega

theorem discrete_path {M : ℝ → Op d} (hc : ContinuousOn M (Set.Icc 0 1))
    (hh : ∀ t ∈ Set.Icc (0:ℝ) 1, (M t).IsHermitian)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, Discrete (M t)) {k : ℕ} (hk : k < Fintype.card d) :
    E (M 1) (k+1) = E (M 0) (k+1) := by
  have hf : ContinuousOn (fun t => E (M t) (k+1)) (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff] at hc ⊢
    intro y hy ε hε
    obtain ⟨δ,hδ,he⟩ := hc y hy ε hε
    refine ⟨δ,hδ,fun x hx h => ?_⟩
    have hu := he x hx h
    rw [dist_eq_norm] at hu
    rw [Real.dist_eq]
    exact (spectral_weyl (hh x hx) (hh y hy) hk).trans_lt hu
  have hn := fun t ht => (hd t ht).E (hh t ht) hk
  exact le_antisymm
    (nat_path_order hf hn (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one))
    (nat_path_order hf hn (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one))

theorem Discrete.two : Discrete ((2:ℝ) • (1:Op d)) := by
  intro v r hv he
  rw [Matrix.smul_mulVec,Matrix.one_mulVec] at he
  exact ⟨2,by rw [(smul_left_injective ℝ hv he).symm]; norm_num⟩

omit [DecidableEq n] in
theorem form_commutes {Z : Op d} (h : Z.IsHermitian) (hu : ∀ i, Commute (U i) Z) (P : Op n) :
    Commute (form U P) Z := by
  have hv (i : n) : Commute (star (U i)) Z := by
    have hh : star Z = Z := isHermitian_iff_isSelfAdjoint.mp h
    have ht := congrArg star (hu i).eq.symm
    simp only [star_mul,hh] at ht
    exact ht
  rw [form_eq]
  exact (Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    ((hv i).mul_left (hu j)).smul_left _).smul_left _

end Majorana
end Kitaev
