module

public import Chiral.StreamCompact
public import Chiral.PlaneSquare

/-!
# Passing from finite cells to a common local expression on the plane
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

open Paths Pauli

def patch (r : ℕ) : Finset Key := (box r ×ˢ Finset.univ) ×ˢ Finset.univ

theorem in_patch (i : Key) : i ∈ patch r ↔ size i.1.1 ≤ r := by
  simp only [patch,Finset.mem_product,Finset.mem_univ,and_true,mem_box]

theorem cover_patch (ha : ∀ᶠ n in cofinal, Local (0,false) r (A n)) :
    Covered A (patch r) := by
  filter_upwards [ha] with n hn
  rintro ⟨⟨p,b⟩,a⟩ hj
  have h₀ : (T.view n).center = 0 := T.root n
  have hf : (T.view n).flip = false := (T.sample n).front
  have he : r < rad (0:Cell (T.L n)) p := by
    by_contra! hh
    let u := unwrap (0:Cell (T.L n)) p r
    apply hj ((u,b),a) ((in_patch _).mpr (unwrap_size hh))
    have hp : (T.view n).point u = p := by
      rw [View.point_eq,View.signed,hf,h₀]
      exact unwrap_back 0 p r
    simp [key,View.site,hp,hf]
  exact hn (p,b) he _

/-- Along the same cofinal choice for all streams, arbitrary bounded matrices
on a fixed ball are represented with norm error tending to zero. -/
theorem fixed_patch (hb : Budget A) (ha : ∀ᶠ n in cofinal, Local (0,false) r (A n)) :
    ∃ X : Expr, X.span ≤ r ∧ Fixed A X :=
  fixed_keys _ (fun i hi => (in_patch i).mp hi) (cover_patch ha) hb

theorem Tower.out (T : Tower Q) : Tendsto T.L cofinal atTop :=
  T.grows.mono_left cofinal_le

theorem Tower.converges (T : Tower Q) : Tendsto T.sample cofinal (readings Q) :=
  tendsto_comap_iff.mpr T.out

end BulkCAR
end Kitaev
