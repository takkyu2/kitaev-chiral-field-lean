module

public import Chiral.SpokeArithmetic
public import Chiral.ColumnResidual

/-!
# Preservation of index order including the two leakage slots
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {D : Ladder d} {x y z w j k : Col} {n m i : ℕ}

theorem flip_valid (hx : valid 0 x = true) : valid 0 (flip x) = true :=
  good_plus (good_push (by decide) (by decide) hx) (good_pull hx 0)

theorem swing_valid (hi : i < 30) (hx : valid 0 x = true) : valid 0 (swing i x) = true :=
  good_plus (good_push (Nat.zero_le i) hi hx) (good_times _ (good_pull hx i))

theorem longitudinal_valid (hx : valid 0 x = true) : valid 0 (longitudinal x) = true :=
  good_plus (good_times _ (swing_valid (by decide) hx))
    (good_times _ (swing_valid (by decide) hx))

theorem neighbor_valid (hx : valid 0 x = true) : valid 0 (neighbor x) = true :=
  good_plus (longitudinal_valid hx) (good_times _ (swing_valid (by decide) hx))

theorem toll_valid (hx : valid 0 x = true) (hs : strict x = true) : valid 0 (toll x) = true :=
  good_plus (good_times _ (good_motion _ hx hs)) (good_times _ (flip_valid (neighbor_valid hx)))

theorem weight_valid (hx : valid 0 x = true) (hs : strict x = true) :
    valid 0 (weightCol x) = true :=
  good_plus (good_times _ hx) (good_plus (good_times _ (good_motion _ hx hs))
    (good_times _ (flip_valid (longitudinal_valid hx))))

theorem w_valid (hw : valid 0 w = true) (hs : strict w = true) :
    valid 0 (deltaW w) = true :=
  good_plus (good_plus (good_times _ (flip_valid good_vac)) (neighbor_valid good_vac))
    (good_times _ (toll_valid hw hs))

theorem z_valid (hw : valid 0 w = true) (hz : valid 0 z = true) (hs : strict z = true) :
    valid 0 (deltaZ w z) = true :=
  good_plus (good_plus (good_times _ good_vac) (good_times _ (flip_valid hw)))
    (good_times _ (toll_valid hz hs))

theorem j_valid (hz : valid 0 (rotate 1 z) = true) (hs : strict (rotate 1 z) = true)
    (hj : valid 0 j = true) (ht : strict j = true) : valid 0 (deltaJ z j) = true :=
  good_plus (good_plus (good_times _ (weight_valid hz hs)) (good_times _ good_vac))
    (good_times _ (toll_valid hj ht))

theorem k_valid (hj : valid 0 j = true) (hk : valid 0 k = true) (hs : strict k = true) :
    valid 0 (deltaK j k) = true :=
  good_plus (good_times _ (flip_valid hj)) (good_times _ (toll_valid hk hs))

end Defect.Spokes
end Kitaev
