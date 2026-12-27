module

public import Chiral.Agreement

/-!
# Comparison of the actual covariance entries after changing the physical sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Bloch Matter
open Patch (cell)
open scoped MatrixOrder

section Conjugation
variable {d : Type} [Fintype d] [DecidableEq d] {F Z A V : Op d}

theorem proj_dress (hu : V ∈ unitary (Op d)) (hp : IsStarProjection F) :
    IsStarProjection (dress V F) :=
  ⟨by rw [IsIdempotentElem,← dress_mul hu,hp.isIdempotentElem.eq],
    (dress_herm _ hp.isSelfAdjoint).eq⟩

theorem rank_dress (hu : V ∈ unitary (Op d)) (hp : IsStarProjection F) :
    (dress V F).rank = F.rank := by
  have hv := proj_dress hu hp
  apply Nat.cast_injective (R := ℂ)
  rw [← trace_projector hv.isSelfAdjoint hv.isIdempotentElem.eq,
    ← trace_projector hp.isSelfAdjoint hp.isIdempotentElem.eq]
  exact unitary_trace hu _

theorem two_dress (hu : V ∈ unitary (Op d)) (hf : TwoGap F (clamp Z A)) :
    TwoGap (dress V F) (clamp (dress V Z) (dress V A)) := by
  have he : clamp (dress V Z) (dress V A) = dress V (clamp Z A) := by
    rw [clamp,clamp,dress_add,dress_mul hu,dress_smul,dress_sub,dress_one hu]
  rw [he]
  refine ⟨proj_dress hu hf.proj,?_,?_⟩
  · rw [← dress_mul hu,hf.kill,dress,mul_zero,zero_mul]
  have ht := dress_mono V hf.lower
  rwa [dress_smul,dress_sub,dress_one hu] at ht

theorem bundle_dress (U V : Op d) (B : d → Op (Fin 2)) :
    dress (twice V) (bundle U B) = bundle (V*U) B := by
  have he : twice (V*U) = twice V * twice U := by
    simp [twice,fromBlocks_multiply]
  rw [bundle,bundle,he,dress_chain]

end Conjugation

variable {L : ℕ} [NeZero L] {m : Bool → Bit} {p : Cell L} {T : Obs L}
variable {x y κ : ℝ} {g k : Gauge L} {R n : ℕ} {i : Site L}

theorem TwistAt.polar (ht : TwistAt p m T) {P : Op (Pin L)} (hp : Polar P) :
    Polar (dress (twice ht.gauge) P) := by
  have hu := twice_unit ht.gauge_unit
  refine ⟨proj_dress hu hp.proj,?_⟩
  have hv : (dress (twice ht.gauge) P)ᵀ = dress (twice ht.gauge) Pᵀ := by
    ext i j
    rw [transpose_apply,ht.gauge_entry,ht.gauge_entry,transpose_apply]
    ring
  rw [hv,hp.comp,dress_sub,dress_one hu]

theorem TwistAt.occupy (ht : TwistAt p m T) (hl : Even L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    dress (twice ht.gauge) (occupation (Paths.matrix g x y κ)) =
      occupation (twistedMatrix p m (ht.change g) x y κ) := by
  have hv := (unitary _).mul_mem ht.gauge_unit (orbital_unit g)
  have hh := sheet_pair g hx hy hk
  rw [← ht.matrix,matrix_bundle hl hg,occupation,occupation,dress_smul,dress_add,
    dress_one (twice_unit ht.gauge_unit),hh.sign (orbital_unit g),bundle_dress,
    bundle_dress,hh.sign hv]

theorem band_upper (g : Gauge L) (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1) (u : Cell L) :
    bandHalf g x y κ u ≤ 16 := by
  have he := (reduced_bounds hx hy hk (eigenphase_unit g false u.1)
    (eigenphase_unit g true u.2)).2
  unfold reduced deltaSq at he
  unfold bandHalf
  apply le_of_sq_le_sq _ (by norm_num)
  rw [delta_sq]
  linarith

theorem band_approx (g : Gauge L) {U : Op (Cell L)} (hu : U ∈ unitary (Op (Cell L)))
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hb : |κ| ≤ 1) (n : ℕ) :
    ‖occupation (bundle U (sheet g x y κ)) - SignApprox.approx (bundle U (sheet g x y κ)) n‖ ≤
      SignApprox.err (bulkGap x y κ / 32) n / 2 := by
  have hv := gap_positive hx hy hk
  apply SignApprox.approx_error (sheet_pair g hx hy hk) hu (by positivity) _
    (band_upper _ hx hy hb)
  intro u
  have he := gap_le (p := (eigenphase g false u.1,eigenphase g true u.2))
      ⟨eigenphase_unit _ _ _,eigenphase_unit _ _ _⟩ x y κ
  change bulkGap x y κ ≤ 2 * bandHalf g x y κ u at he
  linarith

theorem TwistAt.nearby (ht : TwistAt p m T) (hl : Even L)
    (hg : nflux g = 0) (hf : nflux (ht.change g) = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hb : |κ| ≤ 1)
    (hp : Corner i R p) {r : ℕ} (hn : r + (n*4+2) ≤ R) {X : Obs L} (ho : Local i r X) :
    Swap.Nearby leg (.inl p) (sector (ht.change g)) X
      (occupation (Paths.matrix (ht.change g) x y κ))
      (dress (twice ht.gauge) (occupation (Paths.matrix g x y κ))) (SignApprox.err (bulkGap x y κ / 32) n) := by
  rw [ht.occupy hl hg hx hy hk]
  intro u v hu _
  have hc : Corner i r p := ⟨by have := hp.1; omega,by have := hp.2; omega⟩
  have ht' : rad i.1 (cell u) ≤ r := le_of_not_gt (fun h => hu (outside ho _ hc _ h))
  apply (matrix_agree hp m _ x y κ).entries (n := n) _ _ u v (by omega)
  · rw [matrix_bundle hl hf]
    exact band_approx _ (orbital_unit _) hx hy hk hb _
  rw [← ht.matrix,matrix_bundle hl hg,bundle_dress]
  exact band_approx _ ((unitary _).mul_mem ht.gauge_unit (orbital_unit _)) hx hy hk hb _

end Paths
end Kitaev
