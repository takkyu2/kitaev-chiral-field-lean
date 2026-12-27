module

public import Chiral.VectorGram

/-!
# Symmetry via exact finite ground eigenstates in the same periodic limit
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace GNS
open Filter Frequency Paths WeakSpin SpinLimit
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {Q : Input} {h : Common Q} {X Y Z : Expr} {z : ℂ}
variable {x y w : LocalVec h}

def eigenReading (w : Reading Q) : Reading Q :=
  { w with
    R := pure (w.F ⟨0,Fintype.card_pos⟩)
    state := band_pure _ _ (show 0 < 3 by decide) }

theorem eigen_tends (Q : Input) : Tendsto eigenReading (readings Q) (readings Q) :=
  tendsto_comap_iff.mpr (grows Q)

theorem commute_eigen (w : Reading Q) :
    (eigenReading w).R * Q.H (eigenReading w).t.side = Q.H (eigenReading w).t.side * (eigenReading w).R :=
  (block_r (Q.herm w.big) w.diag ⟨0,Fintype.card_pos⟩).trans (block_l w.diag _).symm

theorem transfer {d : Type} [Fintype d] [DecidableEq d] {H R : Op d}
    (hh : H.IsHermitian) (hr : R * H = H * R) (A B : Op d) :
    mean R (star (bracket H A) * B) = mean R (star A * bracket H B) := by
  have hc : mean R (H * (star A * B)) = mean R ((star A * B) * H) := by
    rw [mean,mean,← mul_assoc,hr,← mul_assoc R,trace_mul_cycle R]
  rw [bracket,bracket,star_sub,star_mul,star_mul,show star H = H from hh,
    sub_mul,mul_sub,mean_sub,mean_sub,← mul_assoc (star A) H,mul_assoc H, hc,mul_assoc (star A) B]

theorem symmetric (x y : LocalVec h) : gram (D h x) y = gram x (D h y) := by
  apply tendsto_nhds_unique ((gram_limit _ _).comp (eigen_tends Q))
  apply ((gram_limit _ _).comp (eigen_tends Q)).congr
  intro w
  exact (transfer (Q.herm (eigenReading w).big) (commute_eigen w) (values h x (eigenReading w))
    (values h y (eigenReading w))).symm

end GNS
end Kitaev
