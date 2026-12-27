module

public import Chiral.ParityFilter
public import Chiral.UniformFilter
public import Chiral.FarStar

/-!
# Uniform localization and odd time parity of the six-vertex sum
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

open Coupled

theorem env_univ {ι : Type} [Fintype ι] {F : ι → Obs L}
    (h : ∀ i, Envelope p n (F i) d 1) :
    Envelope p n (∑ i, F i) ((Fintype.card ι:ℝ)*d) 1 := by
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using
    Envelope.sum (S := Finset.univ) (fun i _ => h i)

theorem env_six {F : Axis → Axis → Axis → Obs L}
    (h : ∀ a b c, Envelope p n (F a b c) d 1) :
    Envelope p n (six F) (27*d) 1 := by
  have hs (a b c : Axis) : Envelope p n (if distinct a b c then F a b c else 0) d 1 := by
    split
    · exact h _ _ _
    exact (Envelope.zero p n 1).mono zero_le_one (h a b c).nn le_rfl
  have he := env_univ fun a => env_univ fun b => env_univ (hs a b)
  rw [show 27*d = (Fintype.card Axis:ℝ)*((Fintype.card Axis:ℝ)*((Fintype.card Axis:ℝ)*d))
    by simp [Axis]; ring]
  exact he

def starBill (w : ℝ) (n : ℕ) := 27*triBill w 1 n 2

theorem star_env (hx : Near x) (hy : Near y) (hw : 0 < w) (i : Site L) (n : ℕ) :
    Envelope i.1 n (responseStar x y w i) (starBill w n) 1 :=
  (env_six (fun a b c => tricom_env hx hy hw (ends_piece i a) (ends_piece i b)
    (ends_piece i c) n)).neg

theorem star_local (hx : Near x) (hy : Near y) (hw : 0 < w) (n : ℕ) :
    Localized (starField x y w) n (starBill w n) :=
  Eventually.of_forall fun t => star_env hx hy hw (t.center,t.flip) n

theorem Signed.six {F : Axis → Axis → Axis → Family} (h : ∀ a b c, Signed z (F a b c)) :
    Signed z (fun t => Coupled.six fun a b c => F a b c t) := by
  unfold Coupled.six
  refine Signed.sum _ (F := fun a t =>
    ∑ b, ∑ c, if distinct a b c then F a b c t else 0) fun a => ?_
  refine Signed.sum _ (F := fun b t =>
    ∑ c, if distinct a b c then F a b c t else 0) fun b => ?_
  refine Signed.sum _ (F := fun c t => if distinct a b c then F a b c t else 0) fun c => ?_
  by_cases hd : distinct a b c
  · simp only [ite_eq_left hd]; exact h a b c
  simp only [ite_eq_right hd]; exact Signed.zero z

theorem View.origin (t : View) : t.site (0,false) = (t.center,t.flip) := by
  cases h : t.flip <;> simp [View.site,View.point,h,Prod.ext_iff]

theorem signed_ends (r : Tile) (a : Axis) :
    Signed (-1) (fun t => Coupled.ends (t.site (r,false)) a) := by
  have h := (signed_spin (r,false) a).add (signed_spin (r+shift a,true) a)
  simp only [View.neighbor] at h
  exact h

theorem signed_star (hx : Near x) (hy : Near y) (hw : 0 < w) :
    Echo (starField x y w) (-starField x y w) := by
  have hh := (Signed.six fun a b c =>
    (signed_ends 0 a).three (signed_ends 0 b) (signed_ends 0 c) hx hy hw).neg
  simp only [Signed,neg_mul,one_mul,neg_neg,neg_one_smul,View.origin] at hh
  exact hh

end PlaneSpin
end Kitaev
