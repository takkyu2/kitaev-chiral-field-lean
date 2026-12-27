module

public import Chiral.PlanePacket

/-!
# Finite Wick reduction with a varying density matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

def word : List Token → Field
  | [] => 1
  | q :: t => letter q * word t

def expect (X : Field) (p : Point) := mean (R p) (X p)

def contraction (x : Key) (q : Token) (p : Point) : ℂ :=
  if q.1 then 0 else dot (x.2+q.2.2) (label p.side x.1) (label p.side q.2.1)

theorem contracted (x : Key) (q : Token) : HasLimit (contraction x q) := by
  rcases q with ⟨_|_,y⟩
  · exact dot_limit _ _ _
  exact constant 0

theorem move_one (x : Key) (q : Token) (p : Point) :
    star (makeOp x p) * letter q p =
      contraction x q p • 1 - letter q p * star (makeOp x p) := by
  apply eq_sub_of_add_eq
  rcases q with ⟨_|_,y⟩
  · exact packet_car x y p
  have h := congrArg star (packet_skew y x p)
  rw [anti,star_add,star_mul,star_mul,star_zero] at h
  change _ = (0:ℂ) • (1:Spin p)
  rw [zero_smul]
  exact h

theorem drop_left (x : Key) (X : Field) (p : Point) :
    mean (R p) (makeOp x p * X p) = 0 := by
  have hv := congrArg star (packet_vac x p)
  rw [star_mul,star_star,star_zero,show star (R p) = R p from (state p).1.isHermitian] at hv
  rw [mean,← mul_assoc,hv,zero_mul,trace_zero]

theorem drop_right (x : Key) (X : Field) (p : Point) :
    mean (R p) (X p * star (makeOp x p)) = 0 := by
  rw [mean_comm,mean,mul_assoc,packet_vac,mul_zero,trace_zero]

theorem word_append (a b : List Token) : word (a++b) = word a * word b := by
  induction a with
  | nil => rw [List.nil_append,word,one_mul]
  | cons q a ih => rw [List.cons_append,word,word,ih,mul_assoc]

theorem word_snoc (a : List Token) (q : Token) : word (a++[q]) = word a * letter q := by
  rw [word_append,word,word,mul_one]

theorem leap (x : Key) (q : Token) (a b : List Token) (p : Point) :
    expect (word a * letter (true,x) * word (q::b)) p =
      contraction x q p * expect (word (a++b)) p -
      expect (word (a++[q]) * letter (true,x) * word b) p := by
  rw [word_append,word_snoc,word]
  simp only [expect,Pi.mul_apply,show letter (true,x) p = star (makeOp x p) by rfl]
  rw [← mul_assoc _ (letter q p),mul_assoc _ _ (letter q p),move_one,mul_sub,
      Matrix.mul_smul,mul_one,sub_mul,Matrix.smul_mul,Kitaev.mean_sub,mean_smul]
  simp only [mul_assoc]

end Plane

end Defect
end Kitaev
