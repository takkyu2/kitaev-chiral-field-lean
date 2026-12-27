module

public import Chiral.Momentum

/-!
# From the exact vacuum bundle to the discrete Fourier coefficient
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open MeasureTheory
open scoped Topology
variable {V W : Symbol} {a b : Fin 2} {u v : ℕ × ℕ} {ε : ℝ}

theorem bundle_entry (A : Op (Cell L)) (B : Cell L → Op (Fin 2)) (p q : Cell L) (a b : Fin 2) :
    bundle A B (side a p) (side b q) =
      ∑ k, A p k * B k a b * star (A q k) := by
  fin_cases a <;> fin_cases b <;>
    simp [bundle,dress,FluxBound.twice,fibres,side,star_eq_conjTranspose,fromBlocks_conjTranspose,
      fromBlocks_multiply,Matrix.mul_apply,diagonal_apply,mul_ite]

def phase (t : Momentum) (b : Bool) : ℂ := if b then t.2 else t.1

theorem wave_entry (t : Momentum) (k : Cell L) (h : u.1 < L ∧ u.2 < L) :
    waveBasis L (phase t) (corner L u) k = mode u (t * mesh k) / L := by
  simp [waveBasis,corner,ZMod.val_natCast_of_lt h.1,ZMod.val_natCast_of_lt h.2,phase,
    mode,mesh,mark]
  rfl

theorem bundle_average (t : Momentum) (V : Symbol) (hu : u.1 < L ∧ u.2 < L)
    (hv : v.1 < L ∧ v.2 < L) (a b : Fin 2) :
    bundle (waveBasis L (phase t)) (samples L (phase t) V)
      (endpoint L u a) (endpoint L v b) = sampleAvg L (kernel V u v a b) t := by
  rw [endpoint,endpoint,bundle_entry,sampleAvg,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have he : samples L (phase t) V k = V (t * mesh k).1 (t * mesh k).2 := rfl
  rw [wave_entry t k hu,wave_entry t k hv,he,kernel]
  simp only [star_div₀,star_natCast]
  ring

end Effective
end Kitaev
