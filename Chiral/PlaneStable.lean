module

public import Chiral.PlaneFixed
public import Chiral.PlaneWick

/-!
# An algebra acting on the closed space of vacuum columns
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

variable {B D X : Field}

theorem Good.limit (h : Good X) : HasLimit (expect X) := by
  apply from_approx
  intro ε he
  obtain ⟨U,⟨n,r,hu⟩,hv⟩ := h ε he
  have hh := hu.limit []
  rw [word,one_mul] at hh
  refine ⟨expect U,hh,?_⟩
  filter_upwards [hv] with p hp
  rw [expect,expect,← Kitaev.mean_sub]
  exact (norm_mean_le (state p) _).trans hp

def Stable (B : Field) := ∀ X, Good X → Good (B*X)

theorem stable_Q : Good Q := exact_fit ⟨0,1,Span.vac⟩

theorem Stable.mean (h : Stable B) : HasLimit (expect B) := by
  apply identical (h _ stable_Q).limit
  exact Eventually.of_forall (expect_Q B)

theorem Stable.mul (h : Stable B) (k : Stable D) : Stable (B*D) := by
  intro X hx
  rw [mul_assoc]
  exact h _ (k _ hx)

theorem Stable.add (h : Stable B) (k : Stable D) : Stable (B+D) := by
  intro X hx
  rw [add_mul]
  exact Fits.add (h _ hx) (k _ hx) linear_word

theorem Stable.scale (c : ℂ) (h : Stable B) : Stable (c • B) := by
  intro X hx
  rw [smul_mul_assoc]
  exact Fits.scale (h _ hx) linear_word c

theorem Stable.sub (h : Stable B) (k : Stable D) : Stable (B-D) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem stable_one : Stable 1 := by
  intro X hx
  rwa [one_mul]

theorem stable_P : Stable P := by
  intro X hx
  have hp (p : Point) : ‖P p‖ ≤ 1 := Swap.proj_norm (system p).proj
  apply Fits.left hx (uniform_bound hp)
  rintro U ⟨n,r,hu⟩
  rw [hu.sector]
  exact exact_fit ⟨_,_,hu⟩

theorem stable_letter (q : Token) : Stable (letter q) := by
  intro X hx
  apply Fits.left hx (uniform_bound (letter_norm q))
  rintro U ⟨n,r,hu⟩
  exact exact_fit ⟨_,_,hu.cons q⟩

theorem stable_close (h : Stable D) (he : ∀ p, ‖B p - D p‖ ≤ 4 / p.side) : Stable B := by
  intro X hx
  apply Fits.closeMul hx hx.uniform
  intro ε hε
  exact ⟨D,h,(small 4 hε).mono fun p hp => (he p).trans hp.le⟩

def Y (a : Axis) (p : Point) := signAt p.i • arrow (rails p.g) p.f (nbr p.i a)

theorem stable_A : Stable A := by
  apply stable_close ((stable_letter (false,none,0)).add (stable_letter (true,none,0)))
  intro p
  have hh := local_A (rail_legs p.period) p.silent 2
  have he : packet p.side (none,0) = 1 := by funext k; simp [packet,label]
  change ‖A p - (makeOp (none,0) p + star (makeOp (none,0) p))‖ ≤ _
  rw [makeOp,he]
  exact hh

theorem stable_Y (a : Axis) : Stable (Y a) := by
  apply stable_close (((stable_letter (false,some a,0)).sub
    (stable_letter (true,some a,0))).scale Complex.I)
  intro p
  have hh := local_B (rail_legs p.period) p.silent a
  dsimp only at hh
  rw [common_arm] at hh
  have he : packet p.side (some a,0) = armVector a := by funext k; simp [packet,label]
  change ‖Y a p - Complex.I • (makeOp (some a,0) p - star (makeOp (some a,0) p))‖ ≤ _
  rw [makeOp,he]
  exact hh

theorem stable_E (a : Axis) : Stable (E a) := by
  have he : E a = (-Complex.I) • (A * Y a) := by
    funext p
    rw [E,p.silent.link (rail_legs p.period),Pi.smul_apply,Pi.mul_apply,Y,Matrix.mul_smul,smul_smul]
    rfl
  rw [he]
  exact (stable_A.mul (stable_Y a)).scale _

end Plane

end Defect
end Kitaev
