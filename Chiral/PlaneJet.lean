module

public import Chiral.PlaneSand

/-!
# Common limit for two local Clifford derivatives
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}

open Topology
variable {s : Sample x y} {m n : ℕ}


namespace Sample
variable (s : Sample x y)

def jet (i j : Strip) (X : Obs s.t.side) := mean (plus s.R)
  (Soft.grad (s.t.gammaAt s.k j) 1 (Soft.grad (s.t.gammaAt s.k i) 0 (s.feed X)))

theorem jet_eq (i j : Strip) (X : Obs s.t.side) :
    s.jet i j X =
      (s.sand [j,i] [] X + -s.sand [j] [i] X) +
      (s.sand [i] [j] X + -s.sand [] [i,j] X) := by
  simp only [jet,Soft.grad_def,sign₂,one_ne_zero,ite_true,ite_false,neg_smul,
    one_smul,sub_neg_eq_add,mul_sub,sub_mul,mean_sub,mean_add,sand,mon,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one,mul_assoc]
  simp only [sub_eq_add_neg]

theorem jet_add (i j : Strip) (X Y : Obs s.t.side) :
    s.jet i j (X+Y) = s.jet i j X+s.jet i j Y := by
  simp only [jet,feed,Soft.input,compressAt,mul_add,add_mul,map_add,mean_add]

theorem jet_smul (i j : Strip) (z : ℂ) (X : Obs s.t.side) :
    s.jet i j (z • X) = z*s.jet i j X := by
  rw [jet,jet,s.feed_smul,map_smul,map_smul,mean_smul]

theorem jet_sub (i j : Strip) (X Y : Obs s.t.side) :
    s.jet i j (X-Y) = s.jet i j X-s.jet i j Y := by
  simp only [jet,feed,Soft.input,compressAt,mul_sub,sub_mul,map_sub,mean_sub]

theorem sand_le (v w : List Strip) (X : Obs s.t.side) : ‖s.sand v w X‖ ≤ ‖X‖ := by
  apply (norm_mean_le s.plusR _).trans
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (s.mon_le w)).trans
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (s.mon_le v)).trans
    (Soft.input_norm _ _ _))

theorem jet_le (i j : Strip) (X : Obs s.t.side) : ‖s.jet i j X‖ ≤ 4*‖X‖ := by
  rw [s.jet_eq,show 4*‖X‖ = (‖X‖+‖X‖)+(‖X‖+‖X‖) by ring]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans (add_le_add (s.sand_le _ _ _) (by rw [norm_neg]; apply sand_le)))
    ((norm_add_le _ _).trans (add_le_add (s.sand_le _ _ _) (by rw [norm_neg]; apply sand_le)))

end Sample

theorem jet_limit (hx : Near x) (hy : Near y) (i j : Strip) (l : List Letter) :
    PhaseLimit (plane x y) ((-1:ℂ)^l.length*parity i j)
      (fun s => s.jet i j (s.t.op l)) := by
  simp_rw [Sample.jet_eq]
  have h := sand_limit hx hy l
  have hs (v w : List Strip) (he : tint v*tint w = parity i j) :
      PhaseLimit (plane x y) ((-1:ℂ)^l.length*parity i j) (fun s => s.sand v w (s.t.op l)) := by
    simpa only [mul_assoc,he] using h v w
  exact ((hs _ _ (by simp [tint,parity,mul_comm])).add
    (hs _ _ (by simp [tint,parity,mul_comm])).neg).add
      ((hs _ _ (by simp [tint,parity])).add (hs _ _ (by simp [tint,parity])).neg)

end PlaneSpin
end Kitaev
