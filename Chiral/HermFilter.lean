module

public import Chiral.PolarBlock

/-!
# Hermiticity of each ordered polarization
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled

theorem herm_anti (hx : X.IsHermitian) (hy : star Y = -Y) :
    (bracket X Y).IsHermitian := by
  change star _ = _
  rw [bracket,star_sub,star_mul,star_mul,show star X = X from hx,hy,neg_mul,mul_neg]
  abel

omit [NeZero L] in
theorem herm_real (hx : X.IsHermitian) (v : ℝ) : (v • X).IsHermitian := by
  change star _ = _
  rw [star_smul,star_trivial v,show star X = X from hx]

theorem bicom_herm (hx : X.IsHermitian) (hy : Y.IsHermitian) (x y w : ℝ) :
    (bicom x y w X Y).IsHermitian :=
  herm_real (herm_anti (hx.add (channel_herm _ _ _ hx)) (generator_skew _ _ _ hy)) _

theorem tricom_herm (hx : X.IsHermitian) (hy : Y.IsHermitian) (hz : Z.IsHermitian) (x y w : ℝ) :
    (tricom x y w X Y Z).IsHermitian :=
  herm_real (herm_anti (herm_anti ((hx.add hx).add (channel_herm _ _ _ hx))
    (generator_skew _ _ _ hy)) (generator_skew _ _ _ hz)) _

omit [NeZero L] in
theorem herm_sum {ι : Type} {S : Finset ι} {F : ι → Obs L} (hh : ∀ i, (F i).IsHermitian) :
    (∑ i ∈ S, F i).IsHermitian := by
  change star _ = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => hh i

omit [NeZero L] in
theorem herm_six {F : Axis → Axis → Axis → Obs L} (hh : ∀ a b c, (F a b c).IsHermitian) :
    (six F).IsHermitian := by
  refine herm_sum fun a => herm_sum fun b => herm_sum fun c => ?_
  split
  · exact hh _ _ _
  exact Matrix.isHermitian_zero

theorem herm_ends (i : Site L) (a : Axis) : (Coupled.ends i a).IsHermitian :=
  (σ_hermitian _ _).add (σ_hermitian _ _)

theorem herm_star (x y w : ℝ) (i : Site L) : (responseStar x y w i).IsHermitian :=
  (herm_six fun a b c =>
    tricom_herm (herm_ends i a) (herm_ends i b) (herm_ends i c) x y w).neg

end PlaneSpin
end Kitaev
