module

public import Chiral.MixCompare
public import Chiral.TravelFlow
public import Chiral.TravelMask

/-!
# A local two-rotation replacement for the exact exchange of the copies
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {s r l m j w k : ℕ}
variable {A B E F : Op (Pin L)} {a b t : ℝ}

theorem phase_partition (A : Op (Pin L)) (t : ℝ) :
    phaseRun A t * phaseRun (1-A) t = phaseRun 1 t := by
  have hh := (Commute.one_right A).sub_right (Commute.refl A)
  rw [phaseRun,phaseRun,phaseRun,flow,flow,flow,← Matrix.exp_add_of_commute _ _
    ((((hh.smul_left Complex.I).smul_right Complex.I).smul_left t).smul_right t),
    ← smul_add,← smul_add,add_sub_cancel]

def shellLoss (a : ℝ) (m k : ℕ) := 40*(60/(m:ℝ))^k + 19980*m*a

def hardCore (B : Op (Pin L)) (p : Cell L) (r : ℕ) := hard B (pad p r)
def softCore (B F : Op (Pin L)) (p : Cell L) (r : ℕ) := blend (soft B) (soft F) (pad p r)

theorem shell_approx (h : PolarTravel p r w a B) (q : PolarTravel p r w a F)
    (hv : soft F * soft B = soft B) (hl : s + 8*m*w ≤ r)
    (ht : |t| ≤ 2) (hm : 60 ≤ m) (hk : k ≤ m) :
    ‖pad p s * (phaseRun (hardCore B p r) t * phaseRun (softCore B F p r) t -
      phaseRun 1 t)‖ ≤ shellLoss a m k := by
  have hh : s + m*(4*w) + m*(4*w) ≤ r := by
    rw [show s+m*(4*w)+m*(4*w) = s+8*m*w by ring]
    exact hl
  have hd := (pad_proj p r).isSelfAdjoint.star_eq
  have he := h.upper_path.twice (h.lower_path q hv) (hard_star h.herm hd)
    (hard_star h.herm (star_one _)) (blend_star (soft_star h.herm) (soft_star q.herm) hd)
    (soft_star h.herm) hh ht hm hk
  rw [show phaseRun (hard B 1) t * phaseRun (soft B) t = phaseRun 1 t from phase_partition _ _] at he
  apply he.trans_eq
  unfold waveCost shellLoss
  ring

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
variable {C D : Pin L → Op d} {X : Op d}

theorem shell_mix (hc : Pair C D)
    (h : PolarTravel p r w a B) (q : PolarTravel p r w a F)
    (hv : soft F * soft B = soft B) (hl : s + 8*m*w ≤ r)
    (ht : |t| ≤ 2) (hm : 60 ≤ m) (hk : k ≤ m) (hx : Piece C D (pins p s) 0 X) :
    ‖dress (flow (mix C D (softCore B F p r)) t * flow (mix C D (hardCore B p r)) t) X -
      dress (flow (rotor C D) t) X‖ ≤ (pins p s).card*(4*shellLoss a m k)*‖X‖ :=
  local_mix hc (hard_star h.herm (pad_proj p r).isSelfAdjoint.star_eq)
    (hard_symm _ (pad_symm _ _)) (blend_star (soft_star h.herm) (soft_star q.herm)
      (pad_proj p r).isSelfAdjoint.star_eq) (blend_symm (soft_symm _) (soft_symm _) (pad_symm _ _))
    t (shell_approx h q hv hl ht hm hk) hx

end Shell
end Kitaev
