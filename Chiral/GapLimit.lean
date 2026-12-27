module

public import Chiral.GapUpper

/-!
# Thermodynamic limit of the explicitly chiral spin gap and its leading term
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Real Bloch Filter

variable {K : Triple} {κ : ℝ} {L : ℕ} [NeZero L]

def gapConstant (K : Triple) (κ : ℝ) :=
  K 2 * (864 / (spinRate K κ)^3 + 48*π)

theorem width_rate (hk : explicitRegime K κ) (L : ℕ) [NeZero L] :
    spinWidth K κ L ≤ K 2 * (864 / (spinRate K κ)^3) / L := by
  have hc := (size_rate hk).1
  have h := hk.1
  have ht : 0 < (L:ℝ) := by exact_mod_cast (NeZero.pos L)
  let m := 1728 / ((spinRate K κ)^3 * L)
  have hm : 0 < m := by unfold m; positivity
  have he : 1728 / (spinRate K κ ^ 3 * m) ≤ L := by
    unfold m
    field_simp
    exact le_rfl
  have hh := exp_cut hm hc ht he
  have hp := mul_le_mul_of_nonneg_left hh (div_nonneg h.le (by norm_num : (0:ℝ) ≤ 2))
  unfold spinWidth
  unfold m at hp
  linarith only [show K 2 / 2 * (1728 / (spinRate K κ ^ 3 * L)) =
    K 2 * (864 / spinRate K κ ^ 3) / L by ring,hp]

theorem physical_rate (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L) :
    let A := spinH K 0 0 κ L
    |(E A 4 - E A 3) - spinMass K κ| ≤ gapConstant K κ / L := by
  apply (physical_gap_error hk hl hL).trans
  apply (add_le_add (width_rate hk L) le_rfl).trans
  rw [gapConstant]
  exact le_of_eq (by ring)

/-- All positive even sizes, in increasing order. -/
def evenGap (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (n : ℕ) : ℝ :=
  let A := spinH K J h κ (2*(n+1))
  E A 4 - E A 3

theorem physical_limit (hk : explicitRegime K κ) :
    Tendsto (evenGap K 0 0 κ) atTop (nhds (spinMass K κ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (gapConstant K κ / ε)
  refine ⟨max n (sizeCut K κ),?_⟩
  intro m hm
  have ht : n ≤ 2 * (m+1) := by omega
  have hs : sizeCut K κ ≤ 2 * (m+1) := by omega
  rw [Real.dist_eq]
  apply (physical_rate hk (even_two_mul _) hs).trans_lt
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hε).mp (hn.trans_le (Nat.cast_le.mpr ht))

def leadingSpin (K : Triple) (κ : ℝ) := 4 * |κ| * strength (K 0/K 2) (K 1/K 2)

theorem physical_leading (hk : explicitRegime K κ) :
    0 ≤ leadingSpin K κ - spinMass K κ ∧
    leadingSpin K κ - spinMass K κ ≤ 134832 * |κ|^3 / (K 2)^2 := by
  obtain ⟨hz,hx,hy,_,_⟩ := hk
  have he : leadingSpin K κ - spinMass K κ = K 2 *
      (leading (K 0/K 2) (K 1/K 2) (κ/K 2) - bulkGap (K 0/K 2) (K 1/K 2) (κ/K 2)) := by
    rw [leadingSpin,spinMass,leading,abs_div,abs_of_pos hz]
    field_simp
  rw [he]
  obtain ⟨ha,hb⟩ := gap_cubic hx hy (κ/K 2)
  refine ⟨mul_nonneg hz.le ha,(mul_le_mul_of_nonneg_left hb hz.le).trans ?_⟩
  rw [abs_div,abs_of_pos hz]
  exact le_of_eq (by field_simp)

end Paths
end Kitaev
