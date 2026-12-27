module

public import Chiral.RibbonColumns

/-!
# Orthogonal projection onto the space of purifying columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}

variable {S : Submodule ℂ (Op d)} {c : d → Ket d}

def colSpace (S : Submodule ℂ (Op d)) (a : Ket d) (c : d → Ket d) :=
  S.map (assemble a c)

def Fits (S : Submodule ℂ (Op d)) (a : Ket d) (c : d → Ket d) (v : Ket d) (X : Op d) :=
  X ∈ S ∧ (colSpace S a c).starProjection (column v) = family a c X

theorem fit_exists (S : Submodule ℂ (Op d)) (a : Ket d) (c : d → Ket d) (v : Ket d) :
    ∃ X, Fits S a c v X := by
  obtain ⟨X,hX,h⟩ := ((colSpace S a c).orthogonalProjectionOnto (column v)).property
  exact ⟨X,hX,h.symm⟩

theorem Fits.add (h : Fits S a c v X) (g : Fits S a c w Y) : Fits S a c (v+w) (X+Y) :=
  ⟨S.add_mem h.1 g.1,by rw [column_add,map_add,h.2,g.2,family_add]⟩

theorem Fits.scale (h : Fits S a c v X) (z : ℂ) : Fits S a c (z • v) (z • X) :=
  ⟨S.smul_mem z h.1,by rw [column_scale,map_smul,h.2,family_scale]⟩

theorem Fits.bound (h : Fits S a c v X) : ‖family a c X‖ ≤ ‖v‖ := by
  rw [← h.2]
  exact ((colSpace S a c).norm_starProjection_apply_le _).trans_eq (column_norm _)

theorem Fits.error (h : Fits S a c a X) (hone : 1 ∈ S) :
    ‖family a c (X-1)‖^2 ≤ ∑ i, ‖c i‖^2 := by
  have he : (colSpace S a c).starProjection (family a c 1) = family a c 1 :=
    Submodule.starProjection_eq_self_iff.mpr ⟨1,hone,rfl⟩
  have hh := (colSpace S a c).norm_starProjection_apply_le (column a - family a c 1)
  rw [map_sub,h.2,he] at hh
  rw [family_sub,← family_gap a]
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

theorem fit_pair (h : A.IsHermitian) (v : Ket d) (X Y : Op d) :
    inner ℂ (family a c Y) (column (act A v) - family a c (A*X)) =
      inner ℂ (family a c (A*Y)) (column v - family a c X) := by
  have hstar : star A = A := h
  rw [inner_sub_right,inner_sub_right,PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,
    PiLp.inner_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    cases i <;> simp [column,family,seed,act_adj A,hstar]
  apply Finset.sum_congr rfl
  intro i _
  simp [family,act_adj A,hstar]

theorem Fits.multiply (h : Fits S a c v X) (ha : A.IsHermitian)
    (hs : ∀ Y ∈ S, A * Y ∈ S) : Fits S a c (act A v) (A * X) := by
  refine ⟨hs _ h.1,Submodule.eq_starProjection_of_mem_orthogonal ⟨_,hs _ h.1,rfl⟩ ?_⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨Y,hY,rfl⟩
  change inner ℂ (family a c Y) _ = _
  rw [fit_pair ha,← h.2]
  exact (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := colSpace S a c) (column v))
    _ ⟨_,hs _ hY,rfl⟩

end Ribbon
end Kitaev
