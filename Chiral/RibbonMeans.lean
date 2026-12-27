module

public import Chiral.RibbonSeam

/-!
# Uniform indistinguishability outside a strip in a fixed longitudinal sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Bloch Matter Patch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

open Patch (cell)

theorem strip_nearby (ht : TwistAt p f T) (hl : Even L)
    (hg : nflux g = 0) (hf : nflux (ht.change g) = 0)
    (hx : Near x) (hy : Near y) (hk : m ≠ 0) (hb : |m| ≤ 1)
    (hL : 2 ≤ L) (hn : n*4+2 < L/2) (hf' : f (!a) = 0)
    (ho : X ∈ exterior (strip a p (n*4+2))) :
    Swap.Nearby leg (.inl p) (sector (ht.change g)) X
      (occupation (Paths.matrix (ht.change g) x y m))
      (dress (twice ht.gauge) (occupation (Paths.matrix g x y m))) (SignApprox.err (bulkGap x y m / 32) n) := by
  rw [ht.occupy hl hg hx hy hk]
  intro u v hu _
  have hd : n*4+2 < width a p (cell u) :=
    lt_of_not_ge (fun h => hu (ext_pin ho _ _ h))
  apply (agree_far (x := x) (y := y) (m := m) hf' hL hn hd _).entries (n := n)
      _ _ u v (by simp)
  · rw [matrix_bundle hl hf]
    exact band_approx _ (orbital_unit _) hx hy hk hb _
  rw [← ht.matrix,matrix_bundle hl hg,bundle_dress]
  exact band_approx _ ((unitary _).mul_mem ht.gauge_unit (orbital_unit _)) hx hy hk hb _

theorem strip_means (h : Slice g x y m P) (h' : Slice k x y m Q)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : m ≠ 0) (hb : |m| ≤ 1)
    (hn : n*4+2 < L/2) (ha : wind g (!a) = wind k (!a))
    (ho : X ∈ exterior (strip a p (n*4+2))) :
    ‖mean P X - mean Q X‖ ≤
      4 * (Fintype.card (Pin L):ℝ)^2 * SignApprox.err (bulkGap x y m / 32) n * ‖X‖ := by
  let T := seam hl p (switches g k)
  have ht : TwistAt p (switches g k) T := seam_spec hL hl _ _
  have hs := takes_to hL hl (h.live hp) (h'.live hq) ht
  have h1 := (h.present hp).1
  have h2 := (h'.present hq).1
  have hP := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl h1 hx hy hk)
  have hQ := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl h2 hx hy hk)
  have hf := two_dress ht.unit (h.counts hp)
  rw [ht.on_sector,hs,countAt,ht.form] at hf
  have hw : switches g k (!a) = 0 := by simp [switches,ha]
  have he := strip_nearby ht hl h1 (by rw [hs]; exact h2) hx hy hk hb hL hn hw ho
  rw [hs] at he
  have hv := Swap.physical_bound (legs L) _ (sector_proj k) (leg_sector k) hQ (ht.polar hP)
    (h'.counts hq) (h'.rank_one hL hl hq) hf
    ((rank_dress ht.unit h.proj).trans (h.rank_one hL hl hp)) he
    (SignApprox.err_pos _ _).le
  rwa [mean_conjugate ht.unit (ext_seam hl ho hw)] at hv

end Ribbon
end Kitaev
