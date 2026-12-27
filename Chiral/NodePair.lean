module

public import Chiral.NodeCAR

/-!
# Nodal test on an oriented quadratic Majorana term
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

namespace Sample
variable (s : Sample x y) {v w : Strip}

theorem leg_grad (hi : size i.1 ≤ s.span) (hv : size v.1 ≤ s.span) :
    Soft.grad (s.legAt i) 1 (s.legAt v*s.base) = hit i v • s.base := by
  simp only [Soft.grad_def,sign₂,one_ne_zero,ite_false,neg_smul,one_smul,sub_neg_eq_add]
  rw [mul_assoc (s.legAt v) s.base,(s.base_comm i).eq,← mul_assoc,← mul_assoc,
    ← add_mul,s.car hi hv,Matrix.smul_mul,one_mul]

theorem two_grad (hi : size i.1 ≤ s.span) (hv : size v.1 ≤ s.span) (hw : size w.1 ≤ s.span) :
    Soft.grad (s.legAt i) 0 (s.legAt v*s.legAt w*s.base) =
      hit i v • (s.legAt w*s.base)-hit i w • (s.legAt v*s.base) := by
  have ha := congrArg (· * (s.legAt w*s.base)) (s.car hi hv)
  have hb := congrArg (fun X => s.legAt v * (X*s.base)) (s.car hi hw)
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_assoc] at ha hb
  simp only [Soft.grad_def,sign₂,ite_true,one_smul,mul_assoc,(s.base_comm i).eq]
  rw [← ha,← hb]
  abel

theorem jet_pair (hi : size i.1 ≤ s.span) (hj : size j.1 ≤ s.span)
    (hv : size v.1 ≤ s.span) (hw : size w.1 ≤ s.span)
    {X : Obs s.t.side} (he : s.feed X = z • (s.legAt v*s.legAt w*s.base)) :
    s.jet i j X = z*(hit i v*hit j w-hit i w*hit j v) := by
  change mean _ (Soft.grad (s.legAt j) 1 (Soft.grad (s.legAt i) 0 (s.feed X))) = _
  rw [he,map_smul,s.two_grad hi hv hw,map_smul,map_sub,map_smul,map_smul,
    s.leg_grad hj hw,s.leg_grad hj hv,mean_smul,mean_sub,mean_smul,mean_smul,
    mean_smul,mean_smul,s.base_mean,mul_one,mul_one]

end Sample

def legWave (x y : ℝ) (e l : Bool) (i : Strip) :=
  if l = i.2 then tone x y e i.1 else 0

def pairWave (x y : ℝ) (z : ℂ) (i j : Strip) : Table := fun e l f h =>
  4*z*(legWave x y e l i*legWave x y f h j-legWave x y e l j*legWave x y f h i)

theorem hit_sum (hi : size i.1 ≤ r) (x y : ℝ) (e l : Bool) :
    ∑ o ∈ box r, tone x y e o*hit (o,l) i = 2*legWave x y e l i := by
  rw [Finset.sum_eq_single_of_mem i.1 ((mem_box _).mpr hi)]
  · rcases i with ⟨p,b⟩
    simp [hit,legWave,mul_ite,mul_comm]
  exact fun o _ ho => by rw [hit,ite_eq_right (fun he => ho (congrArg Prod.fst he)),mul_zero]

end PlaneSpin
end Kitaev
