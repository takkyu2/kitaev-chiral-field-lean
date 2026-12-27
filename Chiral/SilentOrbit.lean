module

public import Chiral.SilentPattern
public import Chiral.PlaneResponse

/-!
# Cofinal sequence of periodic physical vacua and a normalized silent wave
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

structure Orbit where
  L : ℕ
  [nz : NeZero L]
  large : 2^246 ≤ L
  u : Dye L
  g : Gauge L
  Q : Obs L
  hq : VacuumBlock g 1 1 Q
  t : ℝ
  pos : 0 < t
  guard : Guard g (t • silentLeg u) (home L) (away L)

attribute [instance] Orbit.nz
namespace Orbit
variable (o : Orbit)

abbrev silent := o.t • silentLeg o.u
abbrev view : View := ⟨o.L,0,false⟩
abbrev R := averageState o.Q

theorem sample_sector : sector o.g * o.Q = o.Q :=
  ((o.hq.2.2 o.Q).mp o.hq.1.isIdempotentElem.eq).1

abbrev sample : Sample 1 1 :=
  ⟨o.view,o.guard.even,o.guard.size,o.g,o.guard.flat,0,by simp,o.R,
    average_state o.hq.1 o.hq.2.1,
    by rw [R,averageState,Matrix.mul_smul,o.sample_sector],
    by
      rw [R,averageState,Matrix.mul_smul,((o.hq.2.2 o.Q).mp o.hq.1.isIdempotentElem.eq).2,smul_comm]⟩

def growing := comap Orbit.L atTop

theorem ge (n : ℕ) : ∀ᶠ o in growing, n ≤ o.L := (eventually_ge_atTop n).comap _

instance : growing.NeBot := by
  rw [growing,comap_neBot_iff_frequently,frequently_atTop]
  intro n
  let L := 6*(n+2^246)
  have hL : 2^246 ≤ L := by unfold L; omega
  have hl : 2 ≤ L := by omega
  have hd : 6 ∣ L := dvd_mul_right _ _
  let : NeZero L := ⟨by omega⟩
  obtain ⟨g,_,hg,hp,Q,hq⟩ := periodic_zero hl hd
  let u := ZMod.castHom ((by decide : 3 ∣ 6).trans hd) (ZMod 3)
  obtain ⟨t,ht,hs⟩ := build_guard hl (even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans hd)) hg hp u
  exact ⟨L,by unfold L; omega,⟨L,hL,u,g,Q,hq,t,ht,hs⟩,rfl⟩

theorem to_plane : Tendsto sample growing (plane 1 1) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨n,δ,hδ,h⟩ := plane_iff.mp hU
  change ∀ᶠ o in growing, sample o ∈ U
  filter_upwards [ge n] with o ho using h o.sample ho (by change |(0:ℝ)| < δ; simpa using hδ)

theorem to_view : Tendsto view growing PlaneSpin.large :=
  tendsto_comap_iff.mpr tendsto_comap

def ratio := 2*spinValue o.g o.Q o.silent (home o.L)

theorem certified : Tendsto ratio growing (𝓝 Defect.Plane.isotropic) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := Defect.Plane.uniform_interval hε
  filter_upwards [ge n] with o ho
  rw [Real.dist_eq]
  exact hn _ ho o.guard.even o.g o.guard.flat o.guard.per o.Q o.hq _ o.silent o.guard.center

end Orbit

end PlaneSpin
end Kitaev
