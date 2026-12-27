module

public import Chiral.NodeBonds

/-!
# Signs and normalizations of the two microscopic counterterms
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

def bondWave (x y : ℝ) (a : Axis) := pairWave x y Complex.I sourceSite (targetSite a)
def threeWave (x y : ℝ) :=
  ∑ a : Axis, pairWave x y Complex.I (targetSite a) (targetSite (a+1))

theorem sound_threeSum (x y : ℝ) : Sound x y threeSum (threeWave x y) :=
  sound_sum fun a _ => sound_threeTerm x y a

def join (A : Family) : Family := A+reflect A
def joinTable (M : Table) : Table := fun e l f h =>
  M e l f h + colorSign l*colorSign h*M (!e) (!l) (!f) (!h)

theorem Sound.join (ha : Sound x y A M) (hx : Near x) (hy : Near y) :
    Sound x y (PlaneSpin.join A) (joinTable M) := ha.add (ha.reversal hx hy)

def ab (M : Table) := M false false true true
def diag (M : Table) (l : Bool) := M false l true l
def imbalance (M : Table) := diag M true-diag M false

theorem bond_diag (x y : ℝ) (a : Axis) (e l f : Bool) :
    bondWave x y a e l f l = 0 := by
  cases l <;> simp [bondWave,pairWave,legWave,sourceSite,targetSite]

theorem bond_ab (x y : ℝ) (a : Axis) :
    ab (bondWave x y a) = 4*Complex.I*tone x y true (shift a) := by
  simp [ab,bondWave,pairWave,legWave,sourceSite,targetSite,tone_zero]

theorem three_empty (x y : ℝ) (e f h : Bool) :
    threeWave x y e false f h = 0 ∧ threeWave x y e h f false = 0 := by
  simp [threeWave,Finset.sum_apply,pairWave,legWave,targetSite]

theorem true_tones (hx : Near x) (hy : Near y) :
    tone x y true (shift 0) = Bloch.node x y ∧
    tone x y true (shift 1) = star (Bloch.node y x) ∧ tone x y true (shift 2) = 1 := by
  simpa [Soft.apex,negNode] using tone_shift hx hy true

theorem three_diag (hx : Near x) (hy : Near y) :
    diag (threeWave x y) true = (-8:ℂ)*Bloch.strength x y := by
  obtain ⟨hu,hv,hw⟩ := true_tones hx hy
  have hh (a : Axis) : tone x y false (shift a) = star (tone x y true (shift a)) :=
    (tone_star x y true _).symm
  rw [← S_node hx hy]
  simp only [diag,threeWave,Fin.sum_univ_three,Pi.add_apply,pairWave,legWave,targetSite,
    ite_true,show (0:Axis)+1 = 1 by rfl,show (1:Axis)+1 = 2 by rfl,show (2:Axis)+1 = 0 by rfl,
    hh,hu,hv,hw,star_star,star_one]
  apply Complex.ext <;> simp [Bloch.S,Complex.mul_re,Complex.mul_im] <;> ring

theorem Sound.join_diag (ha : Sound x y A M) (hx : Near x) (hy : Near y) (l : Bool) :
    diag (joinTable M) l = diag M l-diag M (!l) := by
  simp only [diag,joinTable,color_sq,Bool.not_false,Bool.not_true,one_mul,
    ha.swap hx hy false (!l) true (!l),sub_eq_add_neg]

theorem Sound.diag_real (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hh : Actual A) (l : Bool) : star (diag M l) = diag M l := by
  rw [diag,ha.herm hx hy hh]
  exact neg_eq_iff_eq_neg.mpr (ha.swap hx hy false l true l)

theorem Sound.ba (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hh : Actual A) : M false true true false = star (ab M) := by
  rw [ab,ha.herm hx hy hh]
  exact ha.swap hx hy _ _ _ _

end PlaneSpin
end Kitaev
