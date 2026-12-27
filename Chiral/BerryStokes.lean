module

public import Chiral.BerryD

/-!
# Stokes formula for a cylinder with a periodic seam
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real Set MeasureTheory
open scoped MatrixOrder

def rect (l r : ℝ) := Ioc l r ×ˢ Ioc (-π) π
def closedRect (l r : ℝ) := Icc l r ×ˢ Icc (-π) π
def areaInt (g : Scalar) (l r : ℝ) : ℝ :=
  ∫ p in rect l r, g p ∂(volume.prod volume)
def edgeInt (g : Scalar) (t : ℝ) := ∫ s in -π..π, g (t,s)
variable {l r t s : ℝ} {g : Scalar}

theorem side_le : -π ≤ π := by linarith [pi_pos]

theorem int_rect (h : ∀ p ∈ closedRect l r, ContinuousAt g p) :
    IntegrableOn g (rect l r) (volume.prod volume) := by
  have hc : ContinuousOn g (closedRect l r) := fun _ hp => (h _ hp).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem area_split (hg : Continuous g) :
    areaInt g (-π) π = areaInt g (-π) 0 + areaInt g 0 π := by
  have he : rect (-π) π = rect (-π) 0 ∪ rect 0 π := by
    unfold rect
    rw [← Set.union_prod,Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr pi_pos.le) pi_pos.le]
  have hd : Disjoint (rect (-π) 0) (rect 0 π) :=
    Set.disjoint_left.mpr fun _ hp hq => (not_lt.mpr hp.1.2) hq.1.1
  unfold areaInt
  rw [he]
  exact setIntegral_union hd (measurableSet_Ioc.prod measurableSet_Ioc)
    (int_rect fun _ _ => hg.continuousAt) (int_rect fun _ _ => hg.continuousAt)

theorem int_vert (h : ∀ s ∈ Icc (-π) π, ContinuousAt g (t,s)) :
    IntervalIntegrable (fun s => g (t,s)) volume (-π) π := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le side_le]
  exact fun s hs => ((h s hs).comp (f := fun s : ℝ => (t,s))
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

theorem int_horz (hlr : l ≤ r) (h : ∀ t ∈ Icc l r, ContinuousAt g (t,s)) :
    IntervalIntegrable (fun t => g (t,s)) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlr]
  exact fun t ht => ((h t ht).comp (f := fun t : ℝ => (t,s))
    (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt

theorem area_vert (hg : ∀ p ∈ closedRect l r, ContDiffAt ℝ 1 g p)
    (hp : ∀ t : ℝ, g (t,π) = g (t,-π)) :
    areaInt (D e₂ g) l r = 0 := by
  have hi := int_rect fun p h => D_cont (hg p h) e₂
  rw [areaInt,rect,setIntegral_prod _ hi]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have ht' : t ∈ Icc l r := Ioc_subset_Icc_self ht
  rw [← intervalIntegral.integral_of_le side_le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g (t,s)) _ _,
    hp t,sub_self]
  · rw [uIcc_of_le side_le]
    exact fun s hs => D₂ ((hg _ ⟨ht',hs⟩).differentiableAt one_ne_zero)
  exact int_vert fun _ hs => D_cont (hg _ ⟨ht',hs⟩) _

theorem area_horz (hlr : l ≤ r)
    (hg : ∀ p ∈ closedRect l r, ContDiffAt ℝ 1 g p) :
    areaInt (D e₁ g) l r = edgeInt g r - edgeInt g l := by
  have hi := int_rect fun p h => D_cont (hg p h) e₁
  have hc (t : ℝ) (ht : t ∈ Icc l r) :=
    int_vert (g := g) fun _ hs => (hg _ ⟨ht,hs⟩).continuousAt
  unfold IntegrableOn rect at hi
  rw [← Measure.prod_restrict] at hi
  unfold areaInt rect edgeInt
  rw [← Measure.prod_restrict,integral_prod_symm _ hi,
    ← intervalIntegral.integral_of_le side_le,
    ← intervalIntegral.integral_sub (hc r (right_mem_Icc.mpr hlr)) (hc l (left_mem_Icc.mpr hlr))]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le side_le]
  intro s hs
  dsimp only
  rw [← intervalIntegral.integral_of_le hlr]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (t,s))
  · rw [uIcc_of_le hlr]
    exact fun t ht => D₁ ((hg _ ⟨ht,hs⟩).differentiableAt one_ne_zero)
  exact int_horz hlr fun _ ht => D_cont (hg _ ⟨ht,hs⟩) _

theorem cylinder {A B : Scalar} (hlr : l ≤ r)
    (ha : ∀ p ∈ closedRect l r, ContDiffAt ℝ 1 A p)
    (hb : ∀ p ∈ closedRect l r, ContDiffAt ℝ 1 B p)
    (hp : ∀ t : ℝ, A (t,π) = A (t,-π))
    (hc : ∀ p ∈ closedRect l r, g p = D e₁ B p - D e₂ A p) :
    areaInt g l r = edgeInt B r - edgeInt B l := by
  have he : Set.EqOn g (fun p => D e₁ B p - D e₂ A p) (rect l r) :=
    fun p h => hc p (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self h)
  rw [areaInt,rect,setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) he]
  have hf := integral_sub (int_rect fun p h => D_cont (hb p h) e₁)
      (int_rect fun p h => D_cont (ha p h) e₂)
  exact hf.trans (by
    change areaInt (D e₁ B) l r - areaInt (D e₂ A) l r = _
    rw [area_horz hlr hb,area_vert ha hp,sub_zero])

end Berry
end Kitaev
