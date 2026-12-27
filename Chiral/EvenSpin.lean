module

public import Chiral.EvenEnergy
public import Chiral.SoftFlip

/-!
# Applying the physical low-energy cancellation to an even column
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

set_option synthInstance.maxSize 1024

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w : ℕ} {x y κ t C a b : ℝ} {X Y P Z : Obs L}
variable {B F D : Op (Pin L)}

variable {u e q z : ℝ} {V : Obs L} {R J : Op (Duplex (Space L))}

def Cancels (k : Gauge L) (x y κ e : ℝ) (V : Obs L) :=
  Kills (exactH L x y κ) (loopEnergy k x y κ + e) V

theorem even_spin (hL : 2 ≤ L) (he : Cancels k x y κ e V) (hu : 0 < e)
    (hr : ‖R‖ ≤ 1) (hm : ‖copyEnergy k x y κ ^ n * R‖ ≤ b) (p : Cell L) (X : Obs L) :
    ‖observe k p (X*X)*topBlock (Space L)*R‖ ≤ ‖X‖ * (‖X-V‖ + ‖V‖*(e⁻¹)^n*b) := by
  have hh : (exactH L x y κ-loopEnergy k x y κ • (1:Obs L))*sector k =
      sector k * raised leg (matrix k x y κ) (loopEnergy k x y κ) := by
    rw [sub_mul,raised,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,
      ← (form_sector _ _).eq,form_exact hL]
  exact even_test ((legs L).unit (.inl (far p))) (sector_proj k)
    (divide_even (sector_proj _) hh (spinH_hermitian hL _ _ _ _) he hu hr hm X)

def momentError (n : ℕ) (w e : ℝ) := (1+2^n*2)*momentFactor n*(e⁻¹*w)^n

theorem momentError_nn (n : ℕ) {w e : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e) :
    0 ≤ momentError n w e := by
  unfold momentError
  have := moment_pos n
  positivity

theorem parity_spin (hL : 2 ≤ L) (he : Cancels k x y κ e V) (hu : 0 < e)
    (hr : ‖R‖ ≤ 1) (hm : Moments (copyEnergy k x y κ) R n (momentFactor n) q)
    (hj : Reversal (copyEnergy k x y κ) J (observe k p (X*X)) q (z * ‖X‖^2)) :
    ‖observe k p (X*X)*R‖ ≤ ‖X‖ * (2*‖X-V‖ + ‖V‖*momentError n q e) + z*‖X‖^2 := by
  have hv : ‖J*R‖ ≤ 1 := (CStarRing.norm_coe_unitary_mul ⟨_,hj.refl.unit⟩ R).le.trans hr
  apply (by_parity hj.refl hj.parity hj.near hr
    (even_spin hL he hu hr (hm n le_rfl) p X)
    (even_spin hL he hu hv (hj.jets.act hm) p X)).trans_eq
  unfold momentError
  rw [mul_pow]
  ring

end Shell
end Kitaev
