module

public import Chiral.SpinRatio

/-!
# The isotropic physical coefficient as part of the exact transformed Hamiltonian
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Paths Majorana Coupled Patch FluxBound Frequency
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Site L} {p : Cell L}

open Propagation Bloch

theorem periodic_coefficient {L : ℕ} [NeZero L] (hL : 2^246 ≤ L) (h6 : 6 ∣ L) :
    ∃ (k₀ : Gauge L) (P : Obs L) (B : Frame (Space L)),
      nflux k₀ = 0 ∧ periodic k₀ ∧ VacuumBlock k₀ 1 1 P ∧
      Diagonalizes (exactH L 1 1 0) B ∧
      State (averageState P) ∧
      (∀ i, ∃ f k l, Silent i f ∧ Drive i f k x ∧ Drive i f l y ∧
        let X := induce (rails k₀) f k
        let Y := induce (rails k₀) f l
        Commute X P ∧ Commute Y P ∧
        readout P X Y (spinThree i) = 3 * Complex.I ∧
        readout P X Y (spinPaths k₀ i) =
          ((2 * spinValue k₀ P f i:ℝ):ℂ) * readout P X Y (spinThree i)) ∧
      ∀ (J : ℝ) (h : Triple), perturbStrength J h ≤ 1 →
      let A := exactH L 1 1 0
      let e := loopEnergy k₀ 1 1 0
      let R := ray L 1 1 0 e
      let V := perturb L J h
      let U := generator A B barrier V
      let D := channel A B barrier V
      let b := perturbStrength J h
      (NormedSpace.exp U) ∈ unitary (Obs L) ∧ D*P = 0 ∧ P*D = 0 ∧
      (flow U 1 (spinH (fullExchange 1 1 J) J h 0 L) =
        A + D + y₂ V D U + y₃ V D U + fourth A V U) ∧
      P * y₂ V D U * P = -second P R V V ∧
      P * y₃ V D U * P = P * (J • (∑ a : Axis, (h a)^2 • Coupled.joint R a) +
        product h • ∑ i, spinPaths k₀ i) * P ∧
      Order (fourth A V U) (spinFourth 1 1 0 barrier) b 4 ∧
      ‖P * fourth A V U * P‖ ≤ (L:ℝ)^2 * (spinFourth 1 1 0 barrier 0 * b^4) := by
  obtain ⟨g,P,B,hg,hp,hP,ht,he⟩ := periodic_orders hL h6
  have hl := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans h6)
  refine ⟨g,P,B,hg,hp,hP,ht,average_state hP.1 hP.2.1,fun i => ?_,?_⟩
  · obtain ⟨f,k,l,hf,hk,hq⟩ := three_modes ((by decide : 3 ∣ 6).trans h6) i
    exact ⟨f,k,l,hf,hk,hq,local_ratio hL hl hg hp hP hf hk hq⟩
  intro J h hb
  simpa only [spinPaths,Finset.sum_neg_distrib,smul_neg,sub_eq_add_neg,exactRay] using he J h hb

end Wick
end Kitaev
