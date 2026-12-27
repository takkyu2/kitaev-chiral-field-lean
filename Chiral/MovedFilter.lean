module

public import Chiral.BandControl
public import Chiral.CarryWatch

/-!
# Applying the low-energy estimate to the filtered derivative in the moving frame
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

open Scale
variable {L : ℕ} [NeZero L] {p q : Cell L} {B N n j k l s : ℕ}
variable {H K D A X Y P Q R U V : Obs L} {F G : Frame (Space L)}
variable {a b c e f g m r t u v w ε δ : ℝ}

def order (k : ℕ) := 12+k+8+4

theorem moved_one (hu : U ∈ unitary (Obs L)) (hh : K.IsHermitian) (hf : Diagonalizes K G)
    (hg : 0 < g) (hs : g ≤ spacing K) (X : Obs L) :
    (1-dress (star U) (band G))*dress (star U) (channel K G g X)*dress (star U) (band G) = 0 := by
  have h := star_unit hu
  have he := congrArg (dress (star U)) (channel_cross hh hf hg hs X)
  rw [dress_mul h,dress_mul h,dress_sub,dress_one h] at he
  exact he.trans (by simp [dress])

theorem moved_filter {T : Cell L → Obs L}
    (hl : LocalControl H F g (m*(m*w)) b c ε v)
    (hs : TailStep 12 k B m v) (hb : B^2*(m*w/g) ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : Moves U B (order k) (m*w/g) t)
    (hp : ‖band F - dress (star U) (band G)‖ ≤ ε)
    (hk : K.IsHermitian) (hf : Diagonalizes K G) (hg : g ≤ spacing K)
    (hr : Ready K 12 g B m) (hh : ∀ p, (T p).IsHermitian)
    (he : ∀ p, Envelope p 12 (T p) w B) :
    Control H (dress (star U) (channel K G g (∑ p, T p))) b c := by
  have hv := star_unit hu.unit
  have hq : IsStarProjection (dress (star U) (band G)) := by
    have hd := band_proj G
    exact ⟨show dress (star U) (band G) * dress (star U) (band G) = _ by
      rw [← dress_mul hv,hd.isIdempotentElem.eq],
      (dress_herm _ (band_hermitian _)).star_eq⟩
  have hx := hl.sum (T := fun p => dress (star U) (channel K G g (T p))) hq hp
    (fun p => dress_herm _ (channel_herm _ _ _ (hh p)))
    (fun p => hu.localized hs hb ht ht' (hr.low hf (he p)))
    (fun p => moved_one hu.unit hk hf hl.clear.pos hg (T p))
  rw [channel,Propagation.act_sum]
  simpa only [channel,dress,Finset.mul_sum,Finset.sum_mul] using hx

end FinalStep
end Kitaev
