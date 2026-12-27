module

public import Chiral.SpokeCross
public import Chiral.SpokeControl

/-!
# Use a single pair of Jacobi bases on all three edges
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

theorem assembled [Nonempty d] (hu : Legs U) (hf : Silent i f) (hL : 2 ≤ L)
    (hm : Modes T R P (create U f i 2))
    (hs : StarSystem P T (arrow U f i) (linkAt U i) G) (hr : State R) (hp : P*R = R)
    (hi : ∀ a, ‖termR (arrow U f i) G a‖ ≤ 100000/21904)
    (v : Bool → Family) (w z j k : Col) (hz : divisible 1 z = true)
    (hh : ∀ a,
      let D := arm (create U f i 2) v a
      Fit R P T (arrow U f i) (linkAt U i) a (trial D P w) (trial D P z)
        (metric T (linkAt U i) * ket D (rotate 1 z)) (ket D j) (ket D k)) :
    2 * coefficient R (arrow U f i) T (linkAt U i) G ∈
      Set.Icc (61178/100) (61226/100) := by
  let D := arm (create U f i 2) v
  let t a := trial (D a) P z
  let X := termZ (arrow U f i) (linkAt U i) G
  let B := metric T (linkAt U i)
  have he (a b : Axis) (hab : a ≠ b) :
      gram R B (X a-t a) (X a-t a) ≤ 1/10 ∧
      firstVariation R B (X a) (t a) (t b) ∈ Set.Icc (61188/100) (61206/100) := by
    obtain ⟨h₁,h₂⟩ := cross_physical hu hf hab hm hs hr hp hz v
    exact control hs (link_clifford hu hL i) hr (hi a) (hh a) h₁ h₂
  have hu' (a : Axis) : gram R B (X a-t a) (X a-t a) ≤ 1/10 := by
    obtain ⟨b,h⟩ := (by decide : ∀ a : Axis, ∃ b, a ≠ b) a
    exact (he a b h).1
  have h := interval hr (zero_le_one.trans hs.metric_lower) X t hu'
    (fun a b hab => (he a b hab).2)
  rw [coefficient_eq hr]
  rw [show (61178:ℝ)/100 = 61188/100-1/10 by norm_num,
      show (61226:ℝ)/100 = 61206/100+2*(1/10) by norm_num]
  exact h

end Defect.Spokes
end Kitaev
