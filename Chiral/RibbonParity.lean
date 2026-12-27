module

public import Chiral.RibbonReverse
public import Chiral.RibbonSupport
public import Chiral.WholeLoops

/-!
# The longitudinal fermion loop and its two spin sectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {α β γ : Ket (Space L)} {V : Obs L}

theorem Supported.add (h : Supported a p r X) (h' : Supported a p r Y) :
    Supported a p r (X+Y) := (exterior _).add_mem h h'

theorem Supported.smul (h : Supported a p r X) (z : ℂ) :
    Supported a p r (z • X) := (exterior _).smul_mem _ h

theorem Supported.accept (h : Supported a p r X) :
    Supported a p r (Kitaev.accept X) :=
  ((show Supported a p r 1 from ext_one _).add h).smul _

theorem Supported.herm (h : Supported a p r X) : Supported a p r (Ribbon.herm X) :=
  (h.add h.star).smul _

/-- ψ winds along the direction transverse to coordinate a. -/
def parityLoop (a : Bool) (p : Cell L) := -around p (!a) L

theorem parity_supported (a : Bool) (p : Cell L) :
    Supported a p 0 (parityLoop a p) := by
  apply (exterior _).neg_mem
  intro i hi e
  have hh : σ i e ∈ exterior (strip a p 0) :=
    fun j hj b => σ_commute (by rintro rfl; exact (Finset.mem_compl.mp hi) hj) _ _
  apply Commute.symm
  apply word_commute
  intro t _
  apply Commute.symm
  apply ext_link hh
  · simp [along,width_self]
  · rw [add_assoc,← line_succ,along,width_self]

theorem parity_reflect (a : Bool) (p : Cell L) : Reflection (parityLoop a p) :=
  (BulkCAR.full_path _ _).loop.neg

theorem parity_action (h : Slice g x y m P) (a : Bool) :
    parityLoop a (0 : Cell L) * P = (-wind g (!a)) • P := by
  calc
    _ = -(around 0 (!a) L * sector g * P) := by rw [mul_assoc,h.support,parityLoop,neg_mul]
    _ = _ := by rw [around_sector,winding_zero,Matrix.smul_mul,h.support,neg_smul]

theorem parity_pair (h : Slice g x y m (pure α)) (hu : ‖α‖ = 1)
    (hs : wind g (!a) = -1) : act (parityLoop a 0) α = α := by
  simpa [hs] using on_pure hu (parity_action h a)

theorem parity_single (h : Slice g x y m (pure α)) (hu : ‖α‖ = 1)
    (hs : wind g (!a) = 1) : act (parityLoop a 0) α = -α := by
  simpa [hs] using on_pure hu (parity_action h a)

end Ribbon
end Kitaev
