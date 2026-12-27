module

public import Chiral.OrderedCut

/-!
# Two-volume comparison for global ordered flows with arbitrary mesh sizes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}
variable {G : Terms d} {g : ℝ}
variable {N : ℕ → ℕ} {U V : ℕ → Items d}

variable {J : ℕ → Terms d}

def stages (J : ℕ → Terms d) (N : ℕ → ℕ) := picked (product (fun j => total (J j))) N

def portion (J : ℕ → Terms d) (N : ℕ → ℕ) (r : ℕ) :=
  picked (product (fun j => nearby (J j) r)) N

structure Mesh (J : ℕ → Terms d) (N : ℕ → ℕ) (b : ℝ) : Prop where
  pos : ∀ n, 0 < N n
  grows : Tendsto N atTop atTop
  skew : ∀ j n z q, star (J j n z q) = -J j n z q
  moment : ∀ j n z q, Envelope q 11 (J j n z q) (b * (N n:ℝ)⁻¹) 1
  same : ∀ f : ℕ → ℕ, Compatible (d := d) (fun n z q => (N n:ℝ) • J (f n) n z q)

namespace Mesh
variable (h : Mesh J N b)
include h

theorem unit (n z) : stages J N n z ∈ unitary (Obs (d.t n z).side) :=
  ordered_unit (whole_skew (fun j => h.skew j n z)) _

theorem scaled (j n z q) : ‖(N n:ℝ) • J j n z q‖ ≤ b := by
  have hp : (0:ℝ) < N n := by exact_mod_cast h.pos n
  rw [norm_smul,Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (h.moment j n z q).norm hp.le).trans_eq
  field_simp

theorem section_match (r : ℕ) : Matches (portion J N r) := by
  apply product_match h.pos h.grows (b := cap r b)
  · intro f
    have hv := (h.same f).near (fun n z q => h.scaled (f n) n z q) r
    convert hv using 1
    funext n z
    simp only [picked,boost,nearby,Finset.smul_sum]
  · intro j n z
    simp only [nearby,star_sum,h.skew,Finset.sum_neg_distrib]
  intro j n z
  simp only [boost,nearby,Finset.smul_sum]
  exact cap_bound (h.scaled j n z) _ _

theorem pull (l : List Letter) :
    Matches (d := d) (fun n z => dress (star (stages J N n z)) ((d.t n z).op l)) := by
  apply approximate ⟨1,zero_le_one,fun n z => by
    rw [norm_dress (star_unit (h.unit n z))]
    exact PlaneSpin.norm_word l (d.t n z)⟩
  intro ε he
  obtain ⟨r,hr⟩ := radius_choice (outerBill (wordBill l * Real.exp (rowPrice 5*b)) b) he
  have hv := h.section_match r
  refine ⟨_,(hv.adjoint.mul (letters_match d l)).mul hv,Eventually.of_forall fun n z => ?_⟩
  have ht := cutoff_product (fun j => h.skew j n z)
    (fun j => h.moment j n z) (word_watch (d.t n z) l) (h.pos n) r
  rw [dress,star_star,dress,star_star] at ht
  rw [dress,star_star]
  exact ht.trans hr

end Mesh

end SpinLimit
end Kitaev
