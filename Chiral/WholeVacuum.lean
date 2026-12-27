module

public import Chiral.WholeRelabel
public import Chiral.WordBlocks

/-!
# All signed physical words in one vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective Majorana FluxBound Matter Bloch Soft
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

open QuasiFree

theorem old_word (U : Obs L) (l : List Label) :
    evenWord (fun i => dress U (straight L i)) l = physicalWord U (l.map (labelAt L)) := by
  match l with
  | [] =>
    ext i j
    simp [evenWord,physicalWord,productOp,word,Matrix.toBlocks₁₁,Matrix.one_apply]
  | [i] =>
    simp [evenWord,physicalWord,productOp,word,Swap.gamma]
  | i::j::l =>
    simp only [evenWord,List.map_cons,word_pair,label_site,carried,straight]
    exact congrArg (_ * ·) (old_word U l)

theorem slice_product (hp : Slice g x y m P) (hn : P ≠ 0) (he : Even L)
    (hu : U ∈ unitary (Obs L)) (l : List Label) :
    observed U l * dress U P =
      factor (markSign g) l • (physicalWord U (l.map (labelAt L)) * dress U P) := by
  rw [observed,turn_product he (hp.present hn).1 hu hp.support,old_word]

theorem slice_wick (hp : Slice g x y m P) (hn : P ≠ 0) (he : Even L)
    (hL : 2 ≤ L) (hx : Near x) (hy : Near y) (hk : m ≠ 0)
    (hu : U ∈ unitary (Obs L)) (l : List Label) :
    mean (dress U P) (observed U l) = wick (onGrid g (occupied x y m)) l := by
  have hw := sheet_wick hp hn hL he hx hy hk hu (l.map (labelAt L))
  rw [word_mean,mean_comm,mean,wick_map] at hw
  have hf : onGrid g (occupied x y m) =
      twistPair (markSign g) (fun i j => contractions L (twist g) (occupied x y m)
        (labelAt L i) (labelAt L j)) := by
    funext i j
    rw [twistPair,contractions,label_site,label_site]
    rfl
  rw [mean_comm,mean,slice_product hp hn he hu,trace_smul,smul_eq_mul,hw,hf,twist_wick]

theorem mixed_zero {k : Gauge L} (hp : Slice g x y m P) (hr : Slice k x y m R)
    (hn : R ≠ 0) (hd : g ≠ k) (he : Even L)
    (hu : U ∈ unitary (Obs L)) (l : List Label) :
    dress U P * observed U l * dress U R = 0 := by
  rw [mul_assoc,slice_product hr hn he hu,Matrix.mul_smul,← mul_assoc,word_off hp hr hd hu,smul_zero]

end BulkCAR
end Kitaev
