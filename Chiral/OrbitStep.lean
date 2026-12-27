module

public import Chiral.OrbitNorm

/-!
# Correcting a local representative by the norm of its missing corner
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

def Admissible (p : Cell L) (l : ℕ) (k : Gauge L) (A : Obs L) :=
  star A = A ∧ compressAt k A = A ∧ Stable p l k A

theorem Admissible.minus (hx : Admissible p l k X) (hy : Admissible p l k Y) :
    Admissible p l k (X-Y) := by
  refine ⟨by rw [star_sub,hx.1,hy.1],?_,fun T h hk => (hx.2.2 T h hk).sub_right (hy.2.2 T h hk)⟩
  have he := hx.2.1
  have hv := hy.2.1
  unfold compressAt at *
  rw [mul_sub,sub_mul,he,hv]

theorem adapted (hh : star X = X) (hx : Local (p,false) l X) (k : Gauge L) :
    Admissible p l k (compressAt k X) := by
  have hv := (sector_proj k).isIdempotentElem.eq
  refine ⟨by rw [compressAt,star_mul,star_mul,(sector_proj _).isSelfAdjoint.star_eq,hh,mul_assoc],
    ?_,fun T h hk => ?_⟩
  · rw [compressAt,compressAt,← mul_assoc,← mul_assoc,hv,mul_assoc _ (sector k) (sector k),hv]
  have hz := dressed_comm h.unit ((h.on_sector k).trans (by rw [hk]))
  exact (hz.mul_right (h.inside X hx).symm).mul_right hz

theorem orbit_step (hn : sector k ≠ 0) (hx : Admissible p l k X)
    (hy : Local (p,false) l Y) (hh : star Y = Y) :
    ∃ W : Obs L, Local (p,false) l W ∧ star W = W ∧ compressAt k (Y+W) = X ∧
      ‖W‖ ≤ ‖X - compressAt k Y‖ := by
  have hg := hx.minus (adapted hh hy k)
  refine ⟨_,orbit_local hn hg.2.2,orbit_star _ _ _ hg.1,?_,orbit_norm hg.2.1 _ _⟩
  have he := (orbit_value hg.2.1 p l k).trans (carry_self hn hg.2.2)
  unfold compressAt at *
  rw [mul_add,add_mul,he,add_sub_cancel]

end Soft
end Kitaev
