module

public import Chiral.Polar

/-!
# Exact star compression before taking the massless limit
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

open Coupled Patch

def Off (X : Obs L) := X.IsHermitian ∧ flat L * X * flat L = 0

theorem Off.add (h : Off X) (k : Off Y) : Off (X+Y) :=
  ⟨h.1.add k.1,by rw [mul_add,add_mul,h.2,k.2,add_zero]⟩

theorem ends_off (hl : Even L) (i : Site L) (a : Axis) : Off (Coupled.ends i a) :=
  Off.add ⟨σ_hermitian _ _,field_zero hl _ _⟩ ⟨σ_hermitian _ _,field_zero hl _ _⟩

theorem polar_block {F G : Obs L → Obs L → Obs L → Obs L} (hf : Additive3 F) (hg : Additive3 G)
    (h : ∀ X, Off X → Q * F X X X * Q = Q * G X X X * Q)
    (B : Axis → Obs L) (hb : ∀ a, Off (B a)) :
    Q * six (fun a b c => F (B a) (B b) (B c)) * Q =
    Q * six (fun a b c => G (B a) (B b) (B c)) * Q := by
  rw [hf.mix B,hg.mix B]
  simp only [polarize,mul_add,add_mul,mul_sub,sub_mul,
    h _ (((hb 0).add (hb 1)).add (hb 2)),h _ ((hb 0).add (hb 1)),
    h _ ((hb 0).add (hb 2)),h _ ((hb 1).add (hb 2)),h _ (hb 0),h _ (hb 1),h _ (hb 2)]

theorem polar_paths (R : Obs L) (i : Site L) :
    six (fun a b c => cubic (flat L) R (Coupled.ends i a) (Coupled.ends i b) (Coupled.ends i c)) =
    six (pathTerm R i) := by
  unfold six
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split
  · exact one_path R i ‹_›
  rfl

set_option maxHeartbeats 600000 in
theorem responseStar_block (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (he : d ≤ refEnergy L x y 0 + slack L) (hp : IsStarProjection Q)
    (hq : exactH L x y 0 * Q = d • Q) (hw : 0 < w) (hu : w ≤ barrier) (i : Site L) :
    Q * responseStar x y w i * Q = Q * (-six (pathTerm (ray L x y 0 d) i)) * Q := by
  have hm : |(0:ℝ)| ≤ maxMass 80 := by rw [abs_zero]; exact (maxMass_pos _).le
  rw [responseStar,← polar_paths,mul_neg,neg_mul,mul_neg,neg_mul]
  apply congrArg Neg.neg
  refine polar_block (Q := Q) (tricom_add x y w) (path_add (flat L) (ray L x y 0 d)) ?_ (Coupled.ends i) (ends_off hl i)
  intro X h
  change Q * y₃ X (slow x y w X) (tilt x y w X) * Q = _
  exact (microscopic_coefficients hL hl hx hy hm he (chosen_diag _ _ _)
    hp hq h.1 h.2 hw hu).2.2.2.2.2.trans
      (through_flat hL hl hx hy hm he hp hq (ray L x y 0 d) X).2

end PlaneSpin
end Kitaev
