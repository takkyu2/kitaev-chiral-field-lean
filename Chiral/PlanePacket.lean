module

public import Chiral.PlaneAngle

/-!
# A closed family of wave packets under free commutation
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

abbrev Key := Index × ℕ
abbrev Token := Bool × Key

def packet (L : ℕ) [NeZero L] (q : Key) (k : Cell L) : ℂ :=
  (energyFrac k:ℂ)^q.2 * label L q.1 k

def up (q : Token) : Token := (q.1,q.2.1,q.2.2+1)
def slope (q : Token) : ℂ := if q.1 then -6 else 6

def makeOp (q : Key) (p : Point) := make (C p) (packet p.side q)
def letter (q : Token) (p : Point) := if q.1 then star (makeOp q.2 p) else makeOp q.2 p

theorem packet_dot (L : ℕ) [NeZero L] (x y : Key) :
    pairing (packet L x) (packet L y) = dot (x.2+y.2) (label L x.1) (label L y.1) := by
  rw [pairing,dot]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [packet,packet,star_mul,star_pow,show star (energyFrac k:ℂ) = _ from Complex.conj_ofReal _,
    pow_add,trim]
  split <;> ring

theorem packet_car (x y : Key) (p : Point) :
    anti (star (makeOp x p)) (makeOp y p) =
      dot (x.2+y.2) (label p.side x.1) (label p.side y.1) • (1:Spin p) := by
  rw [makeOp,makeOp,(modes p).car_make,packet_dot]

theorem packet_skew (x y : Key) (p : Point) : anti (makeOp x p) (makeOp y p) = 0 :=
  (modes p).skew_make _ _

theorem packet_vac (x : Key) (p : Point) : star (makeOp x p) * R p = 0 :=
  (modes p).vac_make _

theorem covered_mem (L : ℕ) [NeZero L] (n : ℕ) : covered L n ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · apply mean_nn
    intro k
    split
    · exact pow_nonneg (frac_mem k).1 _
    exact le_rfl
  refine le_trans ?_ (mean_const (L := L) 1).le
  apply mean_mono
  intro k
  split
  · exact pow_le_one₀ (frac_mem k).1 (frac_mem k).2
  exact zero_le_one

theorem packet_norm (x : Key) (p : Point) : ‖makeOp x p‖ ≤ 1 := by
  have h := covered_mem p.side (x.2+x.2)
  have hs : Real.sqrt (covered p.side (x.2+x.2)) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Real.sq_sqrt h.1,one_pow]; exact h.2
  apply le_trans _ hs
  apply norm_anti (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h.1,packet_car,dot_label]

theorem letter_norm (q : Token) (p : Point) : ‖letter q p‖ ≤ 1 := by
  rw [letter]
  split
  · rw [norm_star]; exact packet_norm _ _
  exact packet_norm _ _

theorem packet_action (x : Key) (p : Point) :
    action (T p) (makeOp x p) = (6:ℂ) • makeOp (x.1,x.2+1) p := by
  rw [makeOp,(modes p).action_make,makeOp,make,make,smul_comm (6:ℂ)]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [packet,energy_frac,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_smul,pow_succ]
  congr 1
  ring

theorem letter_action (q : Token) (p : Point) :
    action (T p) (letter q p) = slope q • letter (up q) p := by
  obtain ⟨b,x⟩ := q
  cases b <;> simp [letter,slope,up,action_star (system p).tstar,packet_action]

end Plane

end Defect
end Kitaev
