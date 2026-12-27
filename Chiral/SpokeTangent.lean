module

public import Chiral.SpokeCrest
public import Chiral.SpokeEndpoint

/-!
# Spin center and each oriented bond vector, including the missing nodes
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

omit [NeZero L] in
theorem nodes_small (hL : 10^430 ≤ L) : (4:ℝ)/L ≤ 1 / 10^10 := by
  have ht := Bath.large hL
  rw [div_le_iff₀ (by linarith : (0:ℝ) < L)]
  linarith

theorem norm_sub_le_of_le_add {X Y Z : Op d} {u w : ℝ}
    (h : ‖X-Y‖ ≤ u) (g : ‖Y-Z‖ ≤ w) : ‖X-Z‖ ≤ u+w := by
  rw [← sub_add_sub_cancel X Y Z]
  exact (norm_add_le _ _).trans (add_le_add h g)

variable [Nonempty d]

theorem axis_error (hL : 10^430 ≤ L) (hu : Legs U) (hf : Silent i f)
    (h : Modes T R P (create U f i 2)) (hv : Balanced L v) (a : Axis) :
    ‖arrow U f i - axis0 (arm (create U f i 2) v a)‖ ≤ 1 / 10^9 := by
  have hu' := (local_A hu hf 2).trans (nodes_small hL)
  have he := anchor h hv a
  have he' := he
  rw [← norm_star,star_sub] at he'
  have hc := diff_add he he'
  exact (norm_sub_le_of_le_add hu' hc).trans (by norm_num)

theorem endpoint_error (hL : 10^430 ≤ L) (hu : Legs U) (hf : Silent i f) (a : Axis) :
    ‖arrow U f i * linkAt U i a - oddPart (make (create U f i 2) (armVector a))‖ ≤
      1 / 10^10 := by
  have hb := local_B hu hf a
  dsimp only at hb
  rw [common_arm] at hb
  have he : arrow U f i * linkAt U i a =
      (-Complex.I) • (signAt i • arrow U f (nbr i a)) := by
    rw [← (at_origin U f i a).2,← endpoint_true hu hf]
    rfl
  rw [he]
  have ht := hb.trans (nodes_small hL)
  rw [← one_mul ‖_‖,← Complex.norm_I,← norm_neg Complex.I,← norm_smul,smul_sub,
    smul_smul (-Complex.I) Complex.I,neg_mul,Complex.I_mul_I,neg_neg,one_smul,norm_neg,Complex.norm_I] at ht
  exact ht

theorem tip_error (hL : 10^430 ≤ L) (hu : Legs U) (hf : Silent i f)
    (h : Modes T R P (create U f i 2)) (hv : Balanced L v) (a : Axis) :
    ‖arrow U f i * linkAt U i a - localTip (arm (create U f i 2) v a)‖ ≤ 3 / 10^9 := by
  have ht := endpoint_error hL hu hf a
  rw [← ray_branch,odd_add] at ht
  have ha := diff_add (odd_error (crest_error h hv a)) (side_error h hv a)
  exact (norm_sub_le_of_le_add ht ha).trans (by norm_num)

end Defect.Spokes
end Kitaev
