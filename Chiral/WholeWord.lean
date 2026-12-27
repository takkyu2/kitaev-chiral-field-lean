module

public import Chiral.WholeWickSigns
public import Chiral.WholePowers
public import Chiral.WholeClifford

/-!
# Exact action of all circuit corrections on every flat vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective FluxBound Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

def straight (L : ℕ) [NeZero L] (i : Label) := stringLeg (site L i)

theorem loop_word (L : ℕ) [NeZero L] (i : Label) (l : List Label) :
    Commute (loops L i) (evenWord (straight L) l) := by
  match l with
  | [] => exact Commute.one_right _
  | [_] => exact Commute.zero_right _
  | j::k::l =>
    rw [evenWord]
    exact ((bar_comm _ _ _).symm.mul_right (loops_string _ _ _)).mul_right (loop_word L i l)

theorem word_value (he : Even L) (hg : nflux g = 0) (l : List Label) :
    evenWord (leg L) l * sector g =
      factor (markSign g) l • (evenWord (straight L) l * sector g) := by
  match l with
  | [] => simp [factor,evenWord]
  | [_] => simp [evenWord]
  | i::j::l =>
    have hc := (loop_word L i (i::j::l)).mul_left (loop_word L j (i::j::l))
    have hf : factor (markSign g) (i::j::l) =
        markSign g i * markSign g j * factor (markSign g) l := by simp [factor,mul_assoc]
    rw [evenWord,mul_assoc,word_value he hg l,Matrix.mul_smul,pair_eq,← mul_assoc,
      mul_assoc (loops L i * loops L j),hf]
    change factor _ l • (loops L i * loops L j * evenWord (straight L) (i::j::l)
      * sector g) = _
    rw [hc.eq,mul_assoc,mul_assoc (loops L i),loops_value he hg,Matrix.mul_smul,
      loops_value he hg,smul_smul,Matrix.mul_smul,smul_smul]
    congr 1
    ring

theorem dress_word (hu : U ∈ unitary (Obs L)) (D : Label → Obs L) (l : List Label) :
    evenWord (fun i => dress U (D i)) l = dress U (evenWord D l) := by
  match l with
  | [] => rw [evenWord,evenWord,dress_one hu]
  | [_] => simp [evenWord,dress]
  | i::j::l =>
    rw [evenWord,evenWord,dress_star,← dress_mul hu,dress_word hu D l,← dress_mul hu]

theorem turn_product (he : Even L) (hg : nflux g = 0) (hu : U ∈ unitary (Obs L))
    (hp : sector g * P = P) (l : List Label) :
    evenWord (fun i => dress U (leg L i)) l * dress U P =
      factor (markSign g) l • (evenWord (fun i => dress U (straight L i)) l * dress U P) := by
  have hh := congrArg (fun X => X * P) (word_value he hg l)
  rw [mul_assoc,hp,Matrix.smul_mul,mul_assoc,hp] at hh
  rw [dress_word hu,dress_word hu,← dress_mul hu,← dress_mul hu,hh,dress_smul]

theorem turn_word (he : Even L) (hg : nflux g = 0) (hu : U ∈ unitary (Obs L))
    (hp : sector g * P = P) (l : List Label) :
    mean (dress U P) (evenWord (fun i => dress U (leg L i)) l) =
      factor (markSign g) l * mean P (evenWord (straight L) l) := by
  rw [dress_word hu,mean_comm,mean_comm P,mean,mean,← dress_mul hu,dress,unitary_trace hu]
  have hh := congrArg (fun X => X * P) (word_value he hg l)
  rw [mul_assoc,hp,Matrix.smul_mul,mul_assoc,hp] at hh
  rw [hh,trace_smul,smul_eq_mul]

end BulkCAR
end Kitaev
