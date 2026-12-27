module

public import Chiral.FourthRange

/-!
# One common periodic physical vacuum block and fourth-order bounds for arbitrary couplings
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev


namespace Propagation
open Frequency Paths Coupled Bloch Patch FluxBound

theorem periodic_orders {L : ℕ} [NeZero L] (hL : 2^246 ≤ L) (h6 : 6 ∣ L) :
    ∃ (k : Gauge L) (P : Obs L) (B : Frame (Space L)),
      nflux k = 0 ∧ periodic k ∧ VacuumBlock k 1 1 P ∧
      Diagonalizes (exactH L 1 1 0) B ∧
      ∀ (J : ℝ) (h : Triple), perturbStrength J h ≤ 1 →
      let A := exactH L 1 1 0
      let e := loopEnergy k 1 1 0
      let R := ray L 1 1 0 e
      let V := perturb L J h
      let U := generator A B barrier V
      let D := channel A B barrier V
      let b := perturbStrength J h
      (NormedSpace.exp U) ∈ unitary (Obs L) ∧ D*P = 0 ∧ P*D = 0 ∧
      (flow U 1 (spinH (fullExchange 1 1 J) J h 0 L) =
        A + D + y₂ V D U + y₃ V D U + fourth A V U) ∧
      P * y₂ V D U * P = -second P R V V ∧
      P * y₃ V D U * P = P * (J • (∑ a : Axis, (h a)^2 • Coupled.joint R a) -
        product h • ∑ i, six (pathTerm R i)) * P ∧
      Order (fourth A V U) (spinFourth 1 1 0 barrier) b 4 ∧
      ‖P * fourth A V U * P‖ ≤ (L:ℝ)^2 * (spinFourth 1 1 0 barrier 0 * b^4) := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hl : Even L := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans h6)
  obtain ⟨k,P,B,hk,hp,hP,ht,hz⟩ := zero_response hL h6
  refine ⟨k,P,B,hk,hp,hP,ht,fun J h hb => ?_⟩
  obtain ⟨hw,hd,hd',hy,-,-⟩ := hz J h barrier barrier_pos le_rfl
  have hv := ((hP.2.2 P).mp hP.1.isIdempotentElem.eq).2
  have hm : |(0:ℝ)| ≤ maxMass 80 := by rw [abs_zero]; exact (maxMass_pos _).le
  have he := sub_le_iff_le_add'.mp
    (abs_le.mp (torus_flat hL near_one near_one (hm.trans (maxMass_le _)) hk)).2
  have hx := (microscopic_coefficients hL hl near_one near_one hm he ht hP.1 hv
    (perturb_herm hs J h) (flat_kill hl J h) barrier_pos le_rfl).2.2.2.2.1
  have hh := spin_fourth hs ht barrier_pos hb
  rw [← original,total]
  exact ⟨hw,hd,hd',expand_exact (commutator_equation
    (spinH_hermitian hs _ _ _ _) ht _ _),hx,hy,hh.1,
    (Swap.compress_norm hP.1 _).trans hh.2⟩

end Propagation
end Kitaev
