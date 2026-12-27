module

public import Chiral.BathVacuum

/-!
# Endpoint reconstruction with explicit operator-norm control at missing frequencies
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

theorem create_mirror (hu : Legs U) (hf : Silent i f) (a : Axis)
    {k : Cell L} (hk : amplitude k ≠ 0) :
    star (create U f i a (-k)) = (2:ℂ)⁻¹ •
      (spinMode U f i a false k + (Complex.I*unitPhase k) • spinMode U f i a true k) := by
  have hh : amplitude (-k) ≠ 0 := by simpa [amplitude_neg] using hk
  rw [create,ite_eq_right hh,polarLeg,star_smul,star_inv₀,star_ofNat,star_sub,
    mode_star hu hf _ _ hk,star_smul,mode_star hu hf _ _ hk,star_mul,unit_neg,
    star_star,show star Complex.I = -Complex.I by simp,mul_neg,mul_comm (unitPhase _),
    neg_smul,sub_neg_eq_add]

theorem even_part (hu : Legs U) (hf : Silent i f) (a : Axis)
    {k : Cell L} (hk : amplitude k ≠ 0) :
    create U f i a k + star (create U f i a (-k)) = spinMode U f i a false k := by
  rw [create_mirror hu hf a hk,create,ite_eq_right hk,polarLeg,← smul_add,
    show ∀ X Y : Op d, X-Y+(X+Y) = X+X by intro X Y; abel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem odd_part (hu : Legs U) (hf : Silent i f) (a : Axis)
    {k : Cell L} (hk : amplitude k ≠ 0) :
    Complex.I • (star (unitPhase k) • (create U f i a k -
      star (create U f i a (-k)))) = spinMode U f i a true k := by
  rw [create_mirror hu hf a hk,create,ite_eq_right hk,polarLeg,← smul_sub,
    show ∀ X Y : Op d, X-Y-(X+Y) = -((2:ℂ) • Y) by intro X Y; rw [two_smul]; abel,
    smul_neg,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),smul_neg,smul_neg,smul_smul,
    smul_smul,mul_mul_mul_comm,unit_cancel hk,mul_one,Complex.I_mul_I,neg_smul,one_smul,neg_neg]

variable {C : Cell L → Op d}

def make (C : Cell L → Op d) (w : Cell L → ℂ) :=
  (L:ℂ)⁻¹ • ∑ k, w k • C k

def weightV (k : Cell L) := star (unitPhase k)

omit [Fintype d] [DecidableEq d] in
theorem make_star (C : Cell L → Op d) (w : Cell L → ℂ)
    (hr : ∀ k, w (-k) = star (w k)) :
    star (make C w) = (L:ℂ)⁻¹ • ∑ k, w k • star (C (-k)) := by
  rw [make,star_smul,star_inv₀,star_natCast,star_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Cell L)) (fun k => star (w k • C k))]
  simp only [Equiv.neg_apply,star_smul,hr,star_star]

theorem local_A [Nonempty d] (hu : Legs U) (hf : Silent i f) (a : Axis) :
    let C := create U f i a
    ‖arrow U f i - (make C 1 + star (make C 1))‖ ≤ 4/L := by
  have h := remove_nodes hu hf a false
    (fun k => create U f i a k + star (create U f i a (-k)))
    (fun k hk => by simp [create,hk,amplitude_neg]) (fun _ => even_part hu hf a)
  dsimp only
  rw [make_star _ _ (by simp),make,← smul_add,← Finset.sum_add_distrib]
  simpa only [Pi.one_apply,one_smul,(at_origin U f i a).1] using h

theorem local_B [Nonempty d] (hu : Legs U) (hf : Silent i f) (a : Axis) :
    let C := create U f i a
    ‖signAt i • arrow U f (nbr i a) -
      Complex.I • (make C weightV - star (make C weightV))‖ ≤ 4/L := by
  have h := remove_nodes hu hf a true
    (fun k => Complex.I • (star (unitPhase k) • (create U f i a k - star (create U f i a (-k)))))
    (fun k hk => by simp [create,hk,amplitude_neg]) (fun _ => odd_part hu hf a)
  dsimp only
  rw [make_star _ _ (by simp [weightV,unit_neg]),make,← smul_sub,← Finset.sum_sub_distrib,
    smul_comm Complex.I,Finset.smul_sum]
  simpa only [weightV,smul_sub,Finset.smul_sum,(at_origin U f i a).2] using h

end Bath

end Defect
end Kitaev
