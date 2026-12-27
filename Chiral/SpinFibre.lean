module

public import Chiral.Selected
public import Chiral.LowRows
public import Chiral.VacLocal

/-!
# The graded vacuum and localized spin inputs in every nonempty ground sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

theorem both_proj {d : Type} [Fintype d] [DecidableEq d] {Z : Op d}
    (h : IsStarProjection Z) : IsStarProjection (both Z) := by
  refine ⟨by simp [IsIdempotentElem,both,fromBlocks_multiply,h.isIdempotentElem.eq],
    by simp [IsSelfAdjoint,both,star_eq_conjTranspose,fromBlocks_conjTranspose,
      show Zᴴ = Z from h.isSelfAdjoint]⟩

theorem spin_fibre (hL : 2 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (hp : Slice k x y κ P) (hn : P ≠ 0) :
    Fibre (gamma leg) (grade (Space L)) (both (sector k)) (plus P) := by
  have h := sector_herm k
  have hq := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl (hp.present hn).1 hx hy hk)
  refine ⟨gamma_graded (legs L),both_proj (sector_proj _),
    atom_plus hp.proj (hp.rank_one hL hl hn),fun i => both_gamma h i (leg_sector _ _),
    both_grade _,by simp [Swap.grade,plus,fromBlocks_multiply],both_plus hp.support,
    _,hq,?_,?_⟩
  · exact plus_kill (clamp_support (sector_proj _) (form_sector _ _) (hp.counts hn)).2.2
  have he : Commute (sector k) (star (leg (.inl 0))) := by
    have hv := congrArg star (leg_sector k (.inl 0)).eq
    rwa [star_mul,star_mul,h.star_eq] at hv
  exact gamma_support (legs L) hq _ he (hp.counts hn)

def input (k : Gauge L) (p : Cell L) (X : Obs L) :=
  extend ((legs L).unit (.inl (far p))) (compressAt k X)

theorem input_norm (k : Gauge L) (p : Cell L) (X : Obs L) : ‖input k p X‖ ≤ ‖X‖ :=
  (NonUnitalStarAlgHom.norm_apply_le (extend ((legs L).unit (.inl (far p)))) (compressAt k X)).trans
    (compress_norm (sector_proj _) _)

theorem input_test (hL : 2 ≤ L) (hs : s < L/2) (hx : Local (p,false) s X) (k : Gauge L) :
    Test (gamma leg) (grade (Space L)) (both (sector k)) (pins p s) 0 (input k p X) := by
  refine ⟨cross_zero.mpr (even_extend _ _),?_,fun i hi => ?_⟩
  · have hu := (legs L).unit (.inl (far p))
    have he : both (sector k) = extend hu (sector k) := by
      rw [extend_apply,dress,(leg_sector k _).eq,mul_assoc,hu.2,mul_one]
      rfl
    rw [he,input,← map_mul,← map_mul,compressAt,← mul_assoc,← mul_assoc,
      (sector_proj k).isIdempotentElem.eq,mul_assoc _ (sector k) (sector k),
      (sector_proj k).isIdempotentElem.eq]
  exact cross_zero.mpr (exterior_extend (legs L) _ _ (outside hx k
    (far_corner hL hs (p,false)) i (lt_of_not_ge fun he => hi ((mem_pins i).mpr he))))

theorem input_mean (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hL : 2 ≤ L) (hl : Even L) (p : Cell L) (X : Obs L) :
    mean (plus P) (input k p X) = mean P X := by
  rw [input,plus_mean]
  exact (Swap.pure_state hp.proj (hp.rank_one hL hl hn)).compress (sector_herm k) hp.support X

end Soft
end Kitaev
