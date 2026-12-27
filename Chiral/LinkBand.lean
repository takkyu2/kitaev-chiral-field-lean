module

public import Chiral.SpreadMap

/-!
# Compactness converts transported projections with small errors to exact intertwiners
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Continuation
open Filter Paths Propagation Frequency Scale Thermal
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {p o : Cell L} {s k n r : ℕ}
variable {H K V W G X Y U P Q R : Obs L} {D F : Frame (Space L)}
variable {a b c d e g t u v w x y : ℝ} {f : ℕ → ℝ}

def Connect (P Q : Obs L) (f : ℕ → ℝ) (b t e : ℝ) :=
  ∃ U, Control U f b t ∧ ‖Q-dress U P‖ ≤ e

namespace Connect

theorem refl (P : Obs L) (f : ℕ → ℝ) (b : ℝ) :
    Connect P P f b 0 0 :=
  ⟨1,Control.one _ _ _,by simp [dress]⟩

theorem mono (h : Connect P Q f b t a) (ha : a ≤ e) : Connect P Q f b t e := by
  obtain ⟨U,hu,he⟩ := h
  exact ⟨U,hu,he.trans ha⟩

theorem trans (h : Connect P Q f b t a) (k : Connect Q R f b u c) :
    Connect P R f b (t+u) (a+c) := by
  obtain ⟨U,hu,he⟩ := h
  obtain ⟨V,hv,hh⟩ := k
  refine ⟨V*U,hu.trans hv,?_⟩
  rw [compose,add_comm a]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (dress V Q) _).trans
  rw [← dress_sub,norm_dress hv.unit]
  exact add_le_add hh he

theorem exact_limit (h : ∀ e : ℝ, 0 < e → Connect P Q f b t e) :
    ∃ U, Control U f b t ∧ Q = dress U P := by
  choose A hA he using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hc (n : ℕ) : A n ∈ Metric.closedBall (0:Obs L) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary (hA n).unit]
  obtain ⟨U,_,φ,hφ,hU⟩ := (isCompact_closedBall (0:Obs L) 1).tendsto_subseq hc
  refine ⟨U,Control.limit hU tendsto_const_nhds (Eventually.of_forall fun i => hA (φ i)),?_⟩
  have hh : Tendsto (fun i => dress (A (φ i)) P) atTop (𝓝 (dress U P)) :=
    (hU.mul tendsto_const_nhds).mul hU.star
  have ht' : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ht'.comp hφ.tendsto_atTop
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub hh).norm ht (Eventually.of_forall fun i => he (φ i))))

theorem mesh {Y : ℝ → Obs L} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hd : 0 < d)
    (h : ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ 1 → u-t ≤ d →
      Connect (Y t) (Y u) f b (u-t) (c*(u-t)^2)) :
    ∃ U, Control U f b (y-x) ∧ Y y = dress U (Y x) := by
  apply exact_limit
  intro e he
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((y-x)/d) (c*(y-x)^2/e))
  obtain ⟨hn,hc⟩ := max_lt_iff.mp hN
  have hp : 0 < (N:ℝ) := (div_nonneg (sub_nonneg.mpr hxy) hd.le).trans_lt hn
  let z := (y-x)/(N:ℝ)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hxy) hp.le
  have hd' : z ≤ d := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp hn).le)
  have hδ : (N:ℝ) * z = y-x := mul_div_cancel₀ _ hp.ne'
  have hb : (N:ℝ) * (c*z^2) ≤ e := by
    have hh := (div_lt_iff₀ he).mp hc
    unfold z
    field_simp
    linarith only [hh]
  have ht (i : ℕ) (hi : i ≤ N) :
      Connect (Y x) (Y (x+i*z)) f b (i*z) (i*(c*z^2)) := by
    induction i with
    | zero => simpa using refl (Y x) f b
    | succ i ih =>
      have hlo : 0 ≤ x+(i:ℝ)*z := by positivity
      have hhi : x+((i+1:ℕ):ℝ)*z ≤ 1 := by
        linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hz,hδ,hy]
      have hj : x+((i+1:ℕ):ℝ)*z-(x+(i:ℝ)*z) = z := by push_cast; ring
      have hu := h _ _ hlo (sub_nonneg.mp (hj.symm ▸ hz)) hhi (hj.trans_le hd')
      rw [hj,Nat.cast_succ,add_mul,one_mul] at hu
      rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
      exact (ih (by omega)).trans hu
  have hl := (ht N le_rfl).mono hb
  rwa [hδ,show x+(y-x)=y by ring] at hl

end Connect

end Continuation
end Kitaev
