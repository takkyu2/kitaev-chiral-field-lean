module

public import Chiral.PairedFilter
public import Chiral.StarMass

/-!
# Coupling dependence of the uncompressed microscopic star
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

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

variable {J K : Obs L} {a₀ b₀ t t' δ : ℝ}

open Coupled

def starVariation (w : ℝ) (n : ℕ) :=
  let u := unfiltered 1 n 2+unfiltered 1 n 2+slowBill w 1 n 2
  let v := tiltBill w 1 n 2
  let du := 0+0+shiftBill w 1 n 1 2
  let dv := shiftBill w 1 n 2 2
  27*(|(1/6:ℝ)| * (8*(8*du*v+8*u*dv)*v+8*(8*u*v)*dv))

theorem star_move (hx : Near x) (hy : Near y) (ha : Near a₀) (hb : Near b₀)
    (hw : 0 < w) (i : Site L) (n : ℕ) :
    Envelope i.1 n (responseStar x y w i - responseStar a₀ b₀ w i)
      (starVariation w n * stepSize x y a₀ b₀) 1 := by
  have he (a : Axis) := linked_filters hx hy ha hb hw (ends_piece i a) n
  have h (a : Axis) := Linked.same (fixed_piece (ends_piece i a) n) (stepSize x y a₀ b₀)
  have hv := env_six fun a b c => ((((((h a).add (h a)).add (he a).1).comm (he b).2).comm
    (he c).2).real (1/6)).change
  have hs (F G : Axis → Axis → Axis → Obs L) :
      six (fun a b c => F a b c-G a b c) = six F-six G := by
    simp only [six,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split <;> simp
  rw [starVariation,mul_assoc 27,show responseStar x y w i - responseStar a₀ b₀ w i =
    -(six (fun a b c => tricom x y w (Coupled.ends i a) (Coupled.ends i b) (Coupled.ends i c) -
      tricom a₀ b₀ w (Coupled.ends i a) (Coupled.ends i b) (Coupled.ends i c))) by
        rw [hs (fun a b c => tricom x y w (Coupled.ends i a) (Coupled.ends i b) (Coupled.ends i c))
          (fun a b c => tricom a₀ b₀ w (Coupled.ends i a) (Coupled.ends i b) (Coupled.ends i c)),
          responseStar,responseStar]; abel]
  exact hv.neg

theorem star_move_view (hx : Near x) (hy : Near y) (ha : Near a₀) (hb : Near b₀)
    (hw : 0 < w) (n : ℕ) :
    Localized (starField x y w-starField a₀ b₀ w) n (starVariation w n * stepSize x y a₀ b₀) :=
  Eventually.of_forall fun t => star_move hx hy ha hb hw (t.center,t.flip) n

end PlaneSpin
end Kitaev
