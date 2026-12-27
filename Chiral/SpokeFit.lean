module

public import Chiral.SpokeReadTests
public import Chiral.SpokePhysical
public import Chiral.SpokeAssembly
public import Chiral.PhysicalCompare

/-!
# Unconditional interval for every large isotropic spin vacuum
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Grid Wick Majorana Bath Bath.Col
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

variable {v : Bool → Family} {x y z : Col}

variable [Nonempty d] {D : Ladder d} {G E : Axis → Op d}

theorem Accurate.fit (h : Accurate T R P A E a D) (hs : StarSystem P T A E G)
    (hr : State R) (ht : T * R = 0) (hp : P * R = R) :
    Fit R P T A E a (trial D P primaryW) (trial D P primaryZ)
      (metric T E * ket D (rotate 1 primaryZ)) (ket D adjointZ) (ket D adjointW) := by
  obtain ⟨hw,hz,hj,hk,_,hy,_⟩ := inputs
  refine fit_of_tests hr (trial_sector hs h.frame _) (trial_sector hs h.frame _)
    (h.rw_close hs ht hp hw) (h.rz_close ht hp hw hz) (h.metric_close ht hy)
    (h.j_close ht hy hj) (h.k_close ht hj hk) ?_ ?_ ?_ (read_tests hr h.frame hp)
  · exact (mul_small (ket_norm h.frame hz) (Swap.proj_norm hs.proj)).trans (by norm_num)
  · exact (ket_norm h.frame hj).trans (by norm_num)
  · exact (ket_norm h.frame hk).trans (by norm_num)

theorem sharp (hL : 10^430 ≤ L) (hu : Legs U) (hf : Silent i f)
    (hm : Modes T R P (create U f i 2))
    (hs : StarSystem P T (arrow U f i) (linkAt U i) G) (hr : State R)
    (ht : T * R = 0) (hp : P * R = R)
    (hi : ∀ a, ‖termR (arrow U f i) G a‖ ≤ 100000/21904) :
    2 * coefficient R (arrow U f i) T (linkAt U i) G ∈
      Set.Icc (61178/100) (61226/100) := by
  obtain ⟨v,hv⟩ := balanced hL
  have hl := le_trans (by decide +kernel : 2 ≤ (10:ℕ)^430) hL
  exact assembled hu hf hl hm hs hr hp hi v primaryW primaryZ adjointZ adjointW
    inputs.2.2.2.2.1 fun a => (accurate hL hu hf hm hv hs a).fit hs hr ht hp

end Defect.Spokes
end Kitaev
