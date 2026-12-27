module

public import Chiral.Coupled

/-!
# A variational bound at zero bare chirality and a fixed flux barrier
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ e : ℝ}

theorem level_cont {d : Type} [Fintype d] [DecidableEq d] {A : ℝ → Op d}
    (hc : Continuous A) (hh : ∀ s, (A s).IsHermitian) {k : ℕ} (hk : k+1 ≤ Fintype.card d) :
    Continuous (fun s => E (A s) (k+1)) := by
  rw [Metric.continuous_iff] at hc ⊢
  intro y ε hε
  obtain ⟨δ,hδ,he⟩ := hc y ε hε
  refine ⟨δ,hδ,fun x h => ?_⟩
  have hu := he x h
  rw [dist_eq_norm] at hu
  rw [Real.dist_eq]
  exact (spectral_weyl (hh _) (hh _) hk).trans_lt hu

theorem reference_cont (L : ℕ) [NeZero L] (x y : ℝ) :
    Continuous (refEnergy L x y) := by
  let D := fun t => generator x y t (signedShift ex (blank L)) (signedShift ey (blank L))
  have hh : Continuous D := by unfold D generator; fun_prop
  have he : Continuous (fun t => magnitude (D t)) :=
    CFC.continuousOn_sqrt.comp_continuous (hh.star.mul hh) fun t => star_mul_self_nonneg (D t)
  have ht : Continuous (fun t => trace (magnitude (D t))) :=
    ((Matrix.traceLinearMap (Pin L) ℂ ℂ).continuous_of_finiteDimensional).comp he
  exact ((Complex.continuous_re.comp ht).neg.div_const 2)

theorem third (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (J : ℝ) (h : Triple) :
    E (total L x y J h κ) 3 ≤ refEnergy L x y κ + slack L := by
  by_cases hk : κ ≠ 0
  · exact trial hL hl hx hy hk hm _ _
  rw [not_ne_iff] at hk
  subst κ
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hd := five_le_dim L hs
  have he := level_cont (A := total L x y J h) (by unfold total exactH spinH; fun_prop)
    (total_herm hs _ _ _ _) (by omega : 2+1 ≤ Fintype.card (Space L))
  have hc := isClosed_le he ((reference_cont L x y).add (continuous_const (y := slack L)))
  have hu : Set.Ioc 0 (maxMass 80) ⊆ {t | E (total L x y J h t) 3 ≤ refEnergy L x y t + slack L} := by
    intro t ht
    exact trial hL hl hx hy ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2) _ _
  exact closure_minimal hu hc (show (0:ℝ) ∈ closure (Set.Ioc 0 (maxMass 80)) by
    rw [closure_Ioc (maxMass_pos 80).ne]; exact Set.left_mem_Icc.mpr (maxMass_pos _).le)

/-- The comparison energy may be extensive and need not be an eigenvalue
of the integrable part. -/
theorem threshold (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) {J : ℝ} {h : Triple} (he : e ≤ E (total L x y J h κ) 3) :
    e ≤ refEnergy L x y κ + slack L := he.trans (third hL hl hx hy hm J h)

theorem off_flat (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L) :
    (2*barrier) • (1-flat L) ≤ (exactH L x y κ - e • (1:Obs L)) * (1-flat L) := by
  let Q := 1-flat L
  have hq := (flat_proj L).one_sub
  have hc : Commute (exactH L x y κ) Q :=
    (Commute.one_right _).sub_right (base_flat _ _)
  have hv := compress_mono (flux_coercive hL hl hx hy hm)
    (isHermitian_iff_isSelfAdjoint.mpr hq.isSelfAdjoint)
  rw [mul_add,add_mul,compress_scalar hq,Matrix.mul_smul,Matrix.smul_mul,
    hq.isIdempotentElem.eq,hq.isIdempotentElem.eq,Majorana.restrict_eq hq hc,← add_smul] at hv
  rw [sub_mul,Matrix.smul_mul,one_mul,le_sub_iff_add_le,← add_smul]
  exact (smul_le_smul_of_nonneg_right (by linarith only [he,slack_le hL]) hq.nonneg).trans hv

end Coupled
end Kitaev
