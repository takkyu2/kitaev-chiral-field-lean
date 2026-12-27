module

public import Chiral.SpinString

/-!
# Removing the route signs and fixing the Fourier orientation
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

theorem twisted_basis (t : Bool → ℂ) :
    waveBasis L t = diagonal (fun p : Cell L => t false ^ p.1.val * t true ^ p.2.val) *
      Grid.basis L := by
  ext p k
  simp [waveBasis,Grid.basis,Grid.wave,diagonal_mul,mul_pow,Grid.root_pow]
  ring

theorem wave_unit {t : Bool → ℂ} (h : ∀ b, ‖t b‖ = 1) :
    waveBasis L t ∈ unitary (Op (Cell L)) := by
  rw [twisted_basis]
  exact (unitary _).mul_mem (diag_unit fun p => by simp [h]) Grid.basis_unit

theorem gauge_split (g : Gauge L) (p : Cell L) :
    gaugePhase g p = signAt g p * (twist g false ^ p.1.val * twist g true ^ p.2.val) := by
  simp [gaugePhase,signAt,Patch.path,route,Patch.place,lineCell,Finset.prod_mul_distrib]
  ring

theorem plane_wave (g : Gauge L) :
    diagonal (signAt g) * orbital g = waveBasis L (twist g) := by
  rw [orbital,← mul_assoc,diagonal_mul_diagonal,twisted_basis]
  congr 2
  funext p
  rw [gauge_split,← mul_assoc,sign_sq,one_mul]

omit [NeZero L] in
theorem double_sign (g : Gauge L) :
    FluxBound.twice (diagonal (signAt g)) =
      diagonal (fun i : Pin L => signAt g (Patch.cell i)) := by
  ext (_|_) (_|_) <;> simp [FluxBound.twice,diagonal_apply,Patch.cell]

theorem bare_bundle (g : Gauge L) (V : Cell L → Op (Fin 2)) (i j : Pin L) :
    bundle (waveBasis L (twist g)) V i j =
      (signAt g (Patch.cell i) * signAt g (Patch.cell j)) * bundle (orbital g) V i j := by
  have h : FluxBound.twice (diagonal (signAt g) * orbital g) =
      FluxBound.twice (diagonal (signAt g)) * FluxBound.twice (orbital g) := by
    simp only [FluxBound.twice,fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add]
  rw [← plane_wave,bundle,h,dress_chain,double_sign]
  change dress _ (bundle (orbital g) V) i j = _
  rw [dress,star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  simp only [Pi.star_apply,sign_real]
  ring

end Effective
end Kitaev
