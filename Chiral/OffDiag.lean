module

public import Chiral.Twists
public import Chiral.Live

/-!
# Boundary measurements outside a ball and exact off-diagonal cancellation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open FluxBound

variable {L : ℕ} [NeZero L] {i : Site L} {r : ℕ} {X T : Obs L} {p q : Cell L}
variable {m : Bool → Bit} {g k : Gauge L}

def winding (g : Gauge L) (q : Cell L) (a : Bool) :=
  ∏ t ∈ Finset.range L, sg (g (q + lineCell L a t,a))

omit [NeZero L] in
theorem winding_zero (g : Gauge L) (a : Bool) : winding g 0 a = wind g a := by
  simp [winding,wind]

omit [NeZero L] in
theorem winding_sq (g : Gauge L) (q : Cell L) (a : Bool) : winding g q a ^ 2 = 1 := by
  rw [winding,sq,← Finset.prod_mul_distrib]
  simp [sg_mul,show sg false = 1 by rfl]

theorem around_segment (q : Cell L) (a : Bool) (g : Gauge L) (n : ℕ) :
    around q a n * sector g =
      (∏ t ∈ Finset.range n, sg (g (q+lineCell L a t,a))) •
        (segment q (q+lineCell L a n) * sector g) := by
  induction n with
  | zero =>
    have he : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    simp [around,he]
  | succ n ih =>
    have h : around q a (n+1) = around q a n * link (q+lineCell L a n) a := by
      rw [around,List.range_succ,word_append,word_cons,word_nil,mul_one]
      rfl
    have hc := (path_sector (segment_path (q+lineCell L a n) (q+lineCell L a n+step a)) g).eq
    rw [h,mul_assoc,link_sector,Matrix.mul_smul,hc,← mul_assoc,ih,Matrix.smul_mul,
      mul_assoc _ (sector g),← hc,← mul_assoc,segment_mul,Finset.prod_range_succ,line_succ,← add_assoc,
      smul_smul,mul_comm (sg _)]

theorem around_sector (q : Cell L) (a : Bool) (g : Gauge L) :
    around q a L * sector g = winding g q a • sector g := by
  have he : lineCell L a L = 0 := by cases a <;> simp [lineCell]
  rw [around_segment,he,add_zero,segment_diag,one_mul]
  rfl

theorem sector_around (q : Cell L) (a : Bool) (g : Gauge L) :
    sector g * around q a L = winding g q a • sector g := by
  have he : Commute (sector g) (around q a L) :=
    word_commute fun _ _ => (path_sector (Path.single _ _) g).symm
  rw [he.eq,around_sector]

theorem TwistAt.live (ht : TwistAt p m T) (hg : Live g) : Live (ht.change g) := by
  have hc : dress T (code L) = code L := by
    rw [dress,ht.keep.eq,mul_assoc,ht.unit.2,mul_one]
  have he := congrArg trace (dress_mul ht.unit (code L) (sector g))
  rw [ht.on_sector,hc,dress,trace_mul_cycle,ht.unit.1,one_mul] at he
  exact fun hh => hg (he.trans hh)

theorem TwistAt.winding (ht : TwistAt p m T) (hg : Live g) (q : Cell L) (a : Bool) :
    winding (ht.change g) q a = sign₂ (m a) * winding g q a := by
  have he := congrArg (dress T) (around_sector q a g)
  rw [dress_mul ht.unit,cross_dress ht.unit (ht.flips q a),ht.on_sector,Matrix.smul_mul,
    around_sector,dress_smul,ht.on_sector,smul_smul] at he
  have hh := smul_left_injective ℂ (ht.live hg).sector_ne he
  rw [← hh,← mul_assoc,sign₂_sq,one_mul]

def switches (g k : Gauge L) (a : Bool) : Bit := if wind g a = wind k a then 0 else 1

omit [NeZero L] in
theorem switches_sign (g k : Gauge L) (a : Bool) :
    sign₂ (switches g k a) * wind g a = wind k a := by
  rcases wind_sign g a with h|h <;> rcases wind_sign k a with f|f <;>
    norm_num [switches,h,f]

theorem takes_to (hL : 2 ≤ L) (hl : Even L) (hg : Live g) (hk : Live k)
    (ht : TwistAt p (switches g k) T) : ht.change g = k := by
  apply (ht.live hg).unique hL hl hk
  intro a
  rw [← winding_zero,ht.winding hg,winding_zero,switches_sign]

theorem same_wind (hL : 2 ≤ L) (hl : Even L) (hg : Live g) (hk : Live k)
    (p : Cell L) (hw : ∀ a, winding g p a = winding k p a) : g = k := by
  have ht := seam_spec hL hl p (switches g k)
  apply hg.unique hL hl hk
  intro a
  have he := ht.winding hg p a
  rw [takes_to hL hl hg hk ht,← hw] at he
  have hn : winding g p a ≠ 0 := by
    intro hz
    have hs := winding_sq g p a
    simp [hz] at hs
  have hh : sign₂ (switches g k a) = 1 :=
    mul_right_cancel₀ hn (by rw [one_mul,← he])
  rw [← switches_sign g k a,hh,one_mul]

theorem local_cancel (hL : 2 ≤ L) (hl : Even L) (hg : Live g) (hk : Live k)
    (hn : g ≠ k) (hp : Corner i r p) (hx : Local i r X) : sector g * X * sector k = 0 := by
  by_contra hv
  apply hn
  apply same_wind hL hl hg hk p
  intro a
  apply smul_left_injective ℂ hv
  have hh := congrArg (fun U => sector g * U * sector k) (local_around hx hp a).eq.symm
  rw [← mul_assoc,sector_around,Matrix.smul_mul,Matrix.smul_mul,
    ← mul_assoc (sector g) X,mul_assoc (sector g * X),around_sector,Matrix.mul_smul] at hh
  exact hh

end Paths
end Kitaev
