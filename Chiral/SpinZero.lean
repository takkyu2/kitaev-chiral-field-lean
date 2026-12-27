module

public import Chiral.JointBlock

/-!
# Microscopic zero-mode response on the nonempty periodic vacuum block
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

open Majorana NormedSpace
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ}

theorem spin_sector (hL : 2 ≤ L) (g : Gauge L) (x y κ : ℝ) :
    Commute (exactH L x y κ) (sector g) := by
  have he := form_exact hL g x y κ
  have ha : star (exactH L x y κ) = exactH L x y κ := spinH_hermitian hL _ _ _ _
  have ht := congrArg star he
  rw [star_mul,star_mul,(sector_proj _).isSelfAdjoint.star_eq,form_star,matrix_star,
    ha,← (form_sector _ _).eq] at ht
  exact he.symm.trans ht

def VacuumBlock (g : Gauge L) (x y : ℝ) (P : Obs L) : Prop :=
  IsStarProjection P ∧ P ≠ 0 ∧ ∀ V, P * V = V ↔ sector g * V = V ∧
    exactH L x y 0 * V = loopEnergy g x y 0 • V

theorem vacuum_block (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (ha : Live g) (hx : Near x) (hy : Near y)
    {i : Cell L} (hi : bandHalf g x y 0 i = 0) : ∃ P, VacuumBlock g x y P := by
  obtain ⟨V,-,hn,hz,hv⟩ := grid_state hL hl hg hp ha hx hy i
  rw [hi,mul_zero,add_zero] at hv
  obtain ⟨P,hP,hq⟩ := joint_block (spinH_hermitian hL _ _ _ _) (sector_proj g)
    (spin_sector hL g x y 0) (loopEnergy g x y 0)
  refine ⟨P,hP,?_,hq⟩
  have he := (hq V).mpr ⟨hz,hv⟩
  intro hu
  exact hn (by rw [hu,zero_mul] at he; exact he.symm)

theorem periodic_zero (hL : 2 ≤ L) (h6 : 6 ∣ L) :
    ∃ g : Gauge L, Live g ∧ nflux g = 0 ∧ periodic g ∧ ∃ P, VacuumBlock g 1 1 P := by
  have hl : Even L := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans h6)
  obtain ⟨g,ha,hg,hp⟩ := periodic_live hL hl
  obtain ⟨i,hi⟩ := periodic_node h6 hp
  exact ⟨g,ha,hg,hp,vacuum_block hL hl hg hp ha near_one near_one hi⟩

/-- Existence is part of the conclusion. The cell period runs over all large
multiples of six, with no smallness condition involving the volume. -/
theorem zero_response (hL : 2^246 ≤ L) (h6 : 6 ∣ L) :
    ∃ (g : Gauge L) (P : Obs L) (B : Frame (Space L)),
      nflux g = 0 ∧ periodic g ∧ VacuumBlock g 1 1 P ∧
      Diagonalizes (exactH L 1 1 0) B ∧
      ∀ (J : ℝ) (h : Triple) (w : ℝ), 0 < w → w ≤ barrier →
      let A := exactH L 1 1 0
      let e := loopEnergy g 1 1 0
      let R := ray L 1 1 0 e
      let V := perturb L J h
      let U := generator A B w V
      let D := channel A B w V
      exp U ∈ unitary (Obs L) ∧ D*P = 0 ∧ P*D = 0 ∧
      P * y₃ V D U * P = P * (J • (∑ a : Axis, (h a)^2 • Coupled.joint R a) -
        product h • ∑ i, six (pathTerm R i)) * P ∧
      P * (star (exp U) * spinH (fullExchange 1 1 J) J h 0 L * exp U) * P =
        e • P - second P R V V + cubic P R V V V + P * fourth A V U * P ∧
      ‖P * fourth A V U * P‖ ≤ ‖b₄ A U‖/24 + ‖b₃ V U‖/6 := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hl : Even L := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans h6)
  obtain ⟨g,-,hg,hp,P,hP⟩ := periodic_zero hs h6
  obtain ⟨B,hb⟩ := eigenbasis_exists (show (exactH L 1 1 0).IsHermitian from spinH_hermitian hs _ _ _ _)
  have hu := ((hP.2.2 P).mp hP.1.isIdempotentElem.eq).2
  have hm : |(0:ℝ)| ≤ maxMass 80 := by rw [abs_zero]; exact (maxMass_pos _).le
  have he := sub_le_iff_le_add'.mp
    (abs_le.mp (torus_flat hL near_one near_one (hm.trans (maxMass_le _)) hg)).2
  refine ⟨g,P,B,hg,hp,hP,hb,fun J h w hw hw' => ?_⟩
  obtain ⟨ht,h₁,h₂,-,h₃,h₄⟩ :=
    spin_conjugation hL hl near_one near_one hm he hb hP.1 hu J h hw hw'
  rw [original] at h₃
  exact ⟨ht,h₁,h₂,(field_exchange hL hl near_one near_one hm he hb hP.1 hu J h hw hw').2,h₃,h₄⟩

end Frequency
end Kitaev
