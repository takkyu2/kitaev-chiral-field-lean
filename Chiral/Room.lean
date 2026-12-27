module

public import Chiral.Cancellation
public import Chiral.RemoveTail
public import Chiral.InitialSetup

/-!
# Explicit volume conditions, imposed only after fixing the coupling and energy scales
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ t C a e v : ℝ} {r m n d N : ℕ}
variable {T : Cell L → Obs L}

def Room (L r : ℕ) (x y κ e t : ℝ) := 2^246 ≤ L ∧ fits L r t (bulkGap x y κ) ∧
  1728/((Patch.rate x y κ)^3*e) ≤ L ∧ slack L ≤ e/4 ∧
  2*(512*r:ℝ)^3/L ≤ e/4

omit [NeZero L] in
theorem eventually_div {c : ℝ} (he : 0 < e) :
    ∀ᶠ L : ℕ in Filter.atTop, c/(L:ℝ) ≤ e := by
  filter_upwards [Filter.eventually_ge_atTop 1,Filter.eventually_ge_atTop ⌈c/e⌉₊] with L hl ht
  have hv : 0 < (L:ℝ) := by exact_mod_cast hl
  rw [div_le_iff₀ hv,mul_comm,← div_le_iff₀ he]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)

omit [NeZero L] in
theorem room_large (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (he : 0 < e) (r : ℕ) (t : ℝ) :
    ∀ᶠ L : ℕ in Filter.atTop, Room L r x y κ e t := by
  unfold Room slack
  refine (Filter.eventually_ge_atTop _).and ((fits_large r t (gap_positive hx hy hk)).and
    (Filter.Eventually.and ?_ ((eventually_div (by positivity)).and (eventually_div (by positivity)))))
  filter_upwards [Filter.eventually_ge_atTop ⌈1728/((Patch.rate x y κ)^3*e)⌉₊] with L hL
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hL)

theorem Room.spectrum (hr : Room L r x y κ e t) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hκ : |κ| ≤ Patch.maxMass 80) (he : 0 < e) :
    Paths.high L x y κ + e ≤ E (exactH L x y κ) 1 + 2*e ∧
      E (exactH L x y κ) 1 - origin L x y κ ≤ e/2 := by
  obtain ⟨P,hp,_⟩ := exact_window hr.1 hl hx hy hk hκ
  have hg := hp.first (gap_positive hx hy hk).le
  have hd : 3 ≤ Fintype.card (Space L) := hp.rank ▸ rank_le_card_width P
  have hv := (E_mono hp.herm (by decide : 1 ≤ 1) (by decide) hd).trans hp.third
  have hf : 4*tolerance L x y κ ≤ e :=
    exp_cut he (Patch.rate_pos hx hy hk) (by exact_mod_cast NeZero.pos L) hr.2.2.1
  unfold Paths.low Paths.high at *
  unfold origin
  constructor <;> linarith only [hg,hv,hf,hr.2.2.2.1,he]

end Shell
end Kitaev
