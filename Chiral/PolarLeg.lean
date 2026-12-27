module

public import Chiral.BathPhase

/-!
# Positive energy splitting of the centered spin modes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

variable {X Y Z T : Op d}

def anti (X Y : Op d) := X*Y+Y*X

omit [DecidableEq d] in
theorem anti_comm (X Y : Op d) : anti X Y = anti Y X := add_comm _ _

omit [DecidableEq d] in
theorem anti_sub (X Y Z : Op d) : anti (X-Y) Z = anti X Z-anti Y Z := by
  rw [anti,anti,anti,sub_mul,mul_sub]; abel

omit [DecidableEq d] in
theorem anti_sub' (X Y Z : Op d) : anti X (Y-Z) = anti X Y-anti X Z := by
  rw [anti,anti,anti,sub_mul,mul_sub]; abel

omit [DecidableEq d] in
theorem anti_scale (t : ℂ) (X Y : Op d) : anti (t • X) Y = t • anti X Y := by
  rw [anti,anti,Matrix.smul_mul,Matrix.mul_smul,smul_add]

omit [DecidableEq d] in
theorem anti_scale' (t : ℂ) (X Y : Op d) : anti X (t • Y) = t • anti X Y := by
  rw [anti,anti,Matrix.smul_mul,Matrix.mul_smul,smul_add]

def polarLeg (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (k : Cell L) : Op d :=
  (2:ℂ)⁻¹ • (spinMode U f i a false k -
    (Complex.I * unitPhase k) • spinMode U f i a true k)

def create (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (k : Cell L) : Op d :=
  if amplitude k = 0 then 0 else polarLeg U f i a k

theorem polar_action (hu : Legs U) (hf : Silent i f) (e : ℝ) (a : Axis)
    {k : Cell L} (hk : amplitude k ≠ 0) :
    action (free U e) (polarLeg U f i a k) =
      (energy k:ℂ) • polarLeg U f i a k := by
  have h₁ : -(2*Complex.I)*amplitude k = -((energy k:ℂ)*(Complex.I*unitPhase k)) := by
    rw [energy,Complex.ofReal_mul,Complex.ofReal_ofNat]
    linear_combination (2*Complex.I)*rho_phase k
  have h₂ : Complex.I*unitPhase k*(2*Complex.I*star (amplitude k)) = -(energy k:ℂ) := by
    rw [energy,Complex.ofReal_mul,Complex.ofReal_ofNat]
    linear_combination 2*unitPhase k*star (amplitude k)*Complex.I_mul_I -
      2*phase_product hk
  rw [polarLeg,map_smul,map_sub,map_smul,mode_action hu hf,mode_action hu hf,
    smul_comm (energy k:ℂ)]
  congr 1
  rw [smul_sub (energy k:ℂ)]
  simp only [rate,phase,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false,
    smul_smul,h₁,h₂,neg_smul]
  abel

theorem create_action (hu : Legs U) (hf : Silent i f) (e : ℝ) (a : Axis) (k : Cell L) :
    action (free U e) (create U f i a k) = (energy k:ℂ) • create U f i a k := by
  unfold create
  split
  · simp
  exact polar_action hu hf e a (by assumption)

theorem adj_pair (hu : Legs U) (hf : Silent i f) (a : Axis) (b c : Bool)
    {k l : Cell L} (hk : amplitude k ≠ 0) (hl : amplitude l ≠ 0) :
    anti (star (spinMode U f i a b k)) (spinMode U f i a c l) =
      if b = c ∧ k = l then (2:Op d) else 0 := by
  have h := mode_car hu hf a b c k l
  dsimp only at h
  have hz := congrArg star (mode_star hu hf a b hk)
  rw [star_star] at hz
  rw [mode_star hu hf _ _ hl,hz] at h
  exact h

theorem plain_pair (hu : Legs U) (hf : Silent i f) (a : Axis) (b c : Bool)
    {k l : Cell L} (hk : amplitude k ≠ 0) (hl : amplitude l ≠ 0) :
    anti (spinMode U f i a b k) (spinMode U f i a c l) =
      if b = c ∧ -k = l then (2:Op d) else 0 := by
  rw [← mode_star hu hf a b hk,adj_pair hu hf _ _ _ (by simpa [amplitude_neg] using hk) hl]

end Bath

end Defect
end Kitaev
