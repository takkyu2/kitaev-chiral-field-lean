module

public import Chiral.SilentLimit
public import Chiral.SilentMeter

/-!
# From a projected microscopic star identity to its nodal mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

namespace Orbit
variable {A : Family} {M : Table} {V : Sheet}

def projects (A : Family) : Prop := ∀ᶠ o in growing,
    o.Q*watch A o*o.Q = o.Q*spinPaths o.g (home o.L)*o.Q

theorem meter_limit (ha : projects A) :
    Tendsto (fun o => o.meter (watch A o)) growing (𝓝 ((Defect.Plane.isotropic:ℂ)*(3*Complex.I))) := by
  apply (certified.ofReal.mul_const (3*Complex.I)).congr'
  filter_upwards [ha] with o h
  have hs := o.read_exact.2.2
  rw [meter,readout,← h] at hs
  exact hs.symm

theorem adjusted (hf : Fades V (watch A)) (ha : projects A) :
    Tendsto (fun o => o.meter (V o)) growing (𝓝 ((Defect.Plane.isotropic:ℂ)*(3*Complex.I))) := by
  obtain ⟨c,hc⟩ := hf
  have he : Tendsto (fun o => 4*c/(o.L:ℝ)^2) growing (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp grows)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc,he.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (meter_limit ha) _ (half_pos hε)] with o ho ht hs
  apply (dist_triangle _ (o.meter (watch A o)) _).trans_lt
  apply (add_lt_add _ hs).trans_eq (add_halves ε)
  rw [dist_eq_norm]
  apply (o.meter_error _ _).trans_lt
  apply lt_of_le_of_lt _ ht
  have hp : 0 < (o.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [ho]

theorem normalization (z : ℝ) :
    changeDet*(4*((z:ℂ)*(3*Complex.I))) = (z:ℂ)*(-8*↑(Bloch.strength 1 1)) := by
  apply Complex.ext <;> simp [changeDet,root,Complex.mul_im,Complex.mul_re,Bloch.strength,
      Bloch.weight]; ring

theorem identification (hs : Sound 1 1 A M) (hv : Localized A 6 d) (ha : projects A)
    (hf : Fades V (watch A)) (hh : ∀ᶠ o in growing, o.watches (V o)) :
    diag M false = 0 ∧
    diag M true = (Defect.Plane.isotropic:ℂ)*(-8*↑(Bloch.strength 1 1)) := by
  constructor
  · apply tendsto_nhds_unique (hf.test false (to_diag hs hv _))
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with o ho using (o.read_pair ho).1.symm
  rw [← normalization]
  apply tendsto_nhds_unique (hf.test true (to_diag hs hv _))
  apply (((adjusted hf ha).const_mul 4).const_mul changeDet).congr'
  filter_upwards [hh] with o ho using (o.read_pair ho).2.symm

theorem calibrated (hs : Sound 1 1 A M) (hv : Localized A 6 d) (ha : projects A)
    (hf : Fades V (watch A)) (hh : ∀ᶠ o in growing, o.watches (V o)) :
    massPart 1 1 M = Defect.Plane.isotropic := by
  obtain ⟨ht,hu⟩ := identification hs hv ha hf hh
  have hz : -8*Bloch.strength 1 1 ≠ 0 := by
    linarith [(strength_bounds near_one near_one).1]
  rw [massPart,imbalance,ht,sub_zero,hu]
  rw [← show ((Defect.Plane.isotropic*(-8*Bloch.strength 1 1):ℝ):ℂ) =
        (Defect.Plane.isotropic:ℂ)*(-8*↑(Bloch.strength 1 1)) by push_cast; rfl,
    Complex.ofReal_re,mul_div_cancel_right₀ _ hz]

end Orbit

end PlaneSpin
end Kitaev
