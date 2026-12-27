module

public import Chiral.OffDiag
public import Chiral.Propagation

/-!
# The spin rotation and the compensating one-particle gauge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound
open Patch (cell)
variable {L : ℕ} [NeZero L] {m : Bool → Bit} {p : Cell L} {T : Obs L}

def TwistAt.gauge (ht : TwistAt p m T) :=
  diagonal fun u => sign₂ (ht.phase u)

theorem TwistAt.gauge_unit (ht : TwistAt p m T) : ht.gauge ∈ unitary (Op (Cell L)) := by
  apply diag_unit
  intro i
  rw [sign₂]
  split <;> simp

theorem sign_star (e : Bit) : star (sign₂ e) = sign₂ e := by
  rw [sign₂]
  split <;> simp

theorem TwistAt.gauge_twice (ht : TwistAt p m T) :
    twice ht.gauge = diagonal (fun i => sign₂ (ht.phase (cell i))) := by
  ext (i|i) (j|j) <;> simp [twice,gauge,diagonal_apply,cell]

theorem TwistAt.gauge_entry (ht : TwistAt p m T) (P : Op (Pin L)) (i j : Pin L) :
    dress (twice ht.gauge) P i j =
      sign₂ (ht.phase (cell i)) * P i j * sign₂ (ht.phase (cell j)) := by
  rw [ht.gauge_twice,dress,star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul,Pi.star_apply,sign_star]

theorem TwistAt.form (ht : TwistAt p m T) (P : Op (Pin L)) :
    dress T (form leg P) = form leg (dress (twice ht.gauge) P) := by
  have hd (l : Pin L → Obs L) : dress T (∑ i, l i) = ∑ i, dress T (l i) := by
    simp only [dress,Finset.mul_sum,Finset.sum_mul]
  have he (i) := cross_dress ht.unit (ht.on_leg i)
  have hs (i) : dress T (star (leg i)) = sign₂ (ht.phase (cell i)) • star (leg i) := by
    rw [← Matter.dress_star,he,star_smul,sign_star]
  simp only [form_eq,dress_smul,hd,dress_mul ht.unit,he,hs,ht.gauge_entry,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

def twistedShift (p : Cell L) (m : Bool → Bit) (k : Gauge L) (a : Bool) :=
  Patch.move (step a) fun u => sg (k (u,a)) * sign₂ (m a * dualLine (u-p) a)

theorem TwistAt.shift (ht : TwistAt p m T) (g : Gauge L) (a : Bool) :
    dress ht.gauge (shift L a g) = twistedShift p m (ht.change g) a := by
  ext u v
  rw [dress,gauge,star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul,Pi.star_apply,sign_star,Paths.shift,shift_entry,twistedShift,Patch.move,Matrix.of_apply,
    ht.changed,delta,sign₂_add,sign₂_add]
  split
  next hv =>
    subst v
    dsimp only
    generalize he : sign₂ (m a * dualLine (u-p) a) = z
    have hz : z * z = 1 := by rw [← he,sign₂_sq]
    calc
      _ = sign₂ (ht.phase u) * sg (g (u,a)) * sign₂ (ht.phase (u+step a)) * (z*z) := by rw [hz,mul_one]
      _ = _ := by ring
  simp

def twistedMatrix (p : Cell L) (m : Bool → Bit) (k : Gauge L) (x y κ : ℝ) :=
  Matter.generator x y κ (twistedShift p m k false) (twistedShift p m k true)

theorem TwistAt.matrix (ht : TwistAt p m T) (g : Gauge L) (x y κ : ℝ) :
    dress (twice ht.gauge) (matrix g x y κ) = twistedMatrix p m (ht.change g) x y κ := by
  rw [Paths.matrix,← Matter.generator_dress ht.gauge_unit,ht.shift,ht.shift,twistedMatrix]

end Paths
end Kitaev
