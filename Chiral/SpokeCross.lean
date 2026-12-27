module

public import Chiral.SpokeRotate
public import Chiral.PhysicalKet

/-!
# Exact cross-direction reduction for the primal and the linear error
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Grid Wick Majorana Bath Bath.Col
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

variable {v : Bool → Family} {x y z : Col}

variable {G : Axis → Op d}

theorem cross_physical (hu : Legs U) (hf : Silent i f) (hab : a ≠ b)
    (hm : Modes T R P (create U f i 2))
    (hs : StarSystem P T (arrow U f i) (linkAt U i) G) (hr : State R) (hp : P*R = R)
    (hz : divisible 1 z = true) (v : Bool → Family) :
    let D := arm (create U f i 2) v
    let B := metric T (linkAt U i)
    let X := termZ (arrow U f i) (linkAt U i) G a
    let t j := trial (D j) P z
    let F := B * ket (D a) (rotate 1 z)
    gram R B (t a) (t b) = gram R 1 (t a) F ∧
      gram R B (X-t a) (t b) = gram R 1 (X-t a) F := by
  let D := arm (create U f i 2) v
  let B := metric T (linkAt U i)
  let X := termZ (arrow U f i) (linkAt U i) G a
  let M := emptyRay (create U f i 2) a b
  let Z := trial (D a) P z
  have hb : star B = B := (zero_le_one.trans hs.metric_lower).isSelfAdjoint
  obtain ⟨he,hx⟩ := empty_physical hu hf hab hm hs
  have ht : Z * R ∈ M := by
    rw [show Z = trial (D a) P z from rfl,trial_R hp]
    exact ((empty_realize hm hab v z).real _) (empty_ground hm a b)
  have hd : (X-Z)*R ∈ M := by rw [sub_mul]; exact M.sub_mem hx ht
  dsimp only
  rw [gr_right (trial_R hp _ _),gr_right (trial_R hp _ _)]
  exact ⟨project_metric hr hm ht hb he hz v,project_metric hr hm hd hb he hz v⟩

end Defect.Spokes
end Kitaev
