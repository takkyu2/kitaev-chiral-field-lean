module

public import Chiral.Excitation

/-!
# The physical periodic spin spectrum contains the entire one-particle grid
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Matter
open Majorana FluxBound
variable {d : Type} [Fintype d] [DecidableEq d]
variable {A : d → Op (Fin 2)} {v : d → ℝ} {U : Op d}

theorem Paired.select (h : Paired A v) (hu : U ∈ unitary (Op d))
    (ht : (bundle U A)ᵀ = -bundle U A) (i : d) :
    ∃ R, R * magnitude (bundle U A) = v i • R ∧ Rᵀ = R ∧ R.trace ≠ 0 := by
  let f : d → ℝ := fun j => if j = i then 1 else 0
  let B := bundle U (fun j => f j • (1:Op (Fin 2)))
  let D := magnitude (bundle U A)
  have hb : B * D = v i • B := by
    dsimp only [B,D]
    rw [h.mag hu,← bundle_mul hu,← bundle_smul]
    congr 1
    funext j
    by_cases he : j = i
    · simp [f,he]
    simp [f,he]
  have hc : D * B = v i • B := by
    dsimp only [B,D]
    rw [h.mag hu,← bundle_mul hu,← bundle_smul]
    congr 1
    funext j
    by_cases he : j = i
    · simp [f,he]
    simp [f,he]
  have htr : tr B = 2 := by
    unfold B
    rw [bundle_real,twice,block_trace,tr_dress hu,tr_rd]
    simp [f,one_add_one_eq_two]
  have hh : Bᵀ * D = v i • Bᵀ := by
    have he := congrArg Matrix.transpose hc
    rwa [transpose_mul,show Dᵀ = D from mag_real (h.star U) ht,transpose_smul] at he
  refine ⟨B+Bᵀ,by rw [add_mul,hb,hh,smul_add],by rw [transpose_add,transpose_transpose,add_comm],?_⟩
  intro he
  rw [trace_add,trace_transpose] at he
  have hz := congrArg Complex.re he
  rw [Complex.add_re,Complex.zero_re] at hz
  unfold tr at htr
  linarith

end Matter

namespace Paths
open Majorana FluxBound Bloch Matter
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ}

theorem periodic_live (hL : 2 ≤ L) (hl : Even L) :
    ∃ g : Gauge L, Live g ∧ nflux g = 0 ∧ periodic g := by
  have he := periodic_trace hL hl
  by_contra hn
  apply zero_ne_one (α := ℂ)
  refine Eq.trans ?_ he
  symm
  apply Finset.sum_eq_zero
  intro g _
  split
  next hp =>
    by_cases hg : nflux g = 0
    · by_contra ht
      exact hn ⟨g,ht,hg,hp⟩
    rw [charged_code hL hg,trace_zero]
  rfl

theorem periodic_count_right (hl : Even L) (hg : nflux g = 0) (hp : periodic g)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    1 ≤ countAt g x y κ + transportCount g x y κ ∧
    countAt g x y κ ≤ transportCount g x y κ + 1 := by
  have hu := corrected_unit hl hg hx hy hk (Set.right_mem_Icc.mpr zero_le_one)
  simp only [one_mul] at hu
  have ha := (occupation_polar (corrected_star _ _ _ _) (corrected_skew _ _ _ _) hu).proj
  have hb := (occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl hg hx hy hk)).proj
  have h := flip_bounds hb ha (double_mode g) (by
    rw [← neg_sub,neg_mul_neg,occupation_change hl hg hx hy hk,mode_square])
  have h₁ := form_mono leg h.1
  have h₂ := form_mono leg h.2
  rw [mode_form hp,map_add] at h₁
  rw [map_add,mode_form hp] at h₂
  exact ⟨h₁,h₂⟩

theorem periodic_dual_vacuum (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (ha : Live g) (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    ∃ W, sector g * W = W ∧ W ≠ 0 ∧
      form (star leg) (occupation (matrix g x y κ)) * W = 0 := by
  obtain ⟨V,hV,hr⟩ := transported_two hL hl hg hx hy hk
  rw [ha.rank hL hl] at hr
  have hn : V ≠ 0 := by intro he; simp [he] at hr
  obtain ⟨hz,-,hv⟩ := clamp_support (sector_proj g) (form_sector _ _) hV
  have hq := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _) (matrix_unit hl hg hx hy hk)
  have ht := periodic_count_right hl hg hp hx hy hk
  apply (legs L).lower_one hq (leg_sector g) hz hn
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec]
  exact zero_forces_one ht.1 ht.2 (by rw [mulVec_mulVec,transportCount,hv,zero_mulVec])

theorem one_spin_mode (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) (ha : Live g) (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (i : Cell L) :
    ∃ V, sector g * V = V ∧ V ≠ 0 ∧
      exactH L x y κ * V = (loopEnergy g x y κ + 2*bandHalf g x y κ i) • V := by
  obtain ⟨W,hz,hn,hw⟩ := periodic_dual_vacuum hL hl hg hp ha hx hy hk
  have hm := matrix_bundle hl hg x y κ
  have ht := matrix_skew g x y κ
  have he := (sheet_pair g hx hy hk).select (orbital_unit g) (by rw [← hm,ht]) i
  rw [← hm] at he
  obtain ⟨R,hr,hs,hc⟩ := he
  have hv (i : Pin L) : Commute (star leg i) (sector g) := by
    have hh := congrArg star (leg_sector g i).eq.symm
    rwa [star_mul,star_mul,(sector_herm g).star_eq] at hh
  obtain ⟨V,hZ,hN,hV⟩ := (legs L).dual.excited (matrix_star _ _ _ _) ht
    (matrix_unit hl hg hx hy hk) hv hz hn hw hr hs hc
  rw [star_star] at hV
  refine ⟨V,hZ,hN,?_⟩
  have hh := congrArg (· * V) (form_exact hL g x y κ)
  rw [mul_assoc,hZ,mul_assoc,hZ] at hh
  rw [← hh,hV]
  rfl

end Paths
end Kitaev
