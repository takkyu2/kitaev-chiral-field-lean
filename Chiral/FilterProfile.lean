module

public import Chiral.LightWindow

/-!
# Arbitrary-order localization of both exact energy filters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

open Real
variable {v g b : ℝ} {F : Frame (Space L)}

/-- The same moment profile is to work on every torus. -/
def Profile (i : Site L) (V : Obs L) (f : ℕ → ℝ) : Prop :=
  ∀ p, ‖V‖ ≤ f p ∧ ∀ r, ‖loss i r V‖ * ((r:ℝ)+1)^p ≤ f p

def filterCost (v g : ℝ) (s n p : ℕ) :=
  (moment n * (1 + 2*(8*(s:ℝ)+1)^p + 2*totalBill*poly p) +
    moment (p+n) * 2 * front v ^ p * timeScale g ^ p) * timeScale g ^ n

theorem filterCost_nn (hv : 0 ≤ v) (hg : 0 < g) (s n p : ℕ) :
    0 ≤ filterCost v g s n p := by
  have h₁ := moment_nn n
  have h₂ := moment_nn (p+n)
  have h₃ := time_pos hg
  have h₄ := bill_nonneg
  have h₅ := poly_pos p
  unfold filterCost front; positivity

theorem filter_profile (hv : 0 ≤ v) (hg : 0 < g) (n : ℕ)
    (hb : ‖V‖ ≤ b)
    (h0 : ‖B‖ ≤ moment n * ‖V‖ * timeScale g ^ n)
    (he : ∀ r, 8*s ≤ r+1 → ∀ p : ℕ, ‖loss i r B‖ ≤
      (moment n * early p r ‖V‖ + moment (p+n) * late p r v ‖V‖ * timeScale g^p) *
        timeScale g ^ n) :
    Profile i B (fun p => filterCost v g s n p * b) := by
  intro p
  have h₁ := moment_nn n
  have h₂ := moment_nn (p+n)
  have h₃ := time_pos hg
  have h₄ := bill_nonneg
  have h₅ := poly_pos p
  have h₆ : 0 ≤ front v := by unfold front; positivity
  let u := timeScale g ^ n
  let a := moment n * ‖V‖ * u
  let d := 2 * a * (8*(s:ℝ)+1)^p
  let e := (moment n * (2 * totalBill * poly p) +
    moment (p+n) * 2 * front v ^ p * timeScale g ^ p) * u * ‖V‖
  have ha : 0 ≤ a := by unfold a u; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hh : 0 ≤ e := by unfold e u; positivity
  have hf : a+d+e ≤ filterCost v g s n p * b := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (filterCost_nn hv hg s n p))
    exact le_of_eq (by unfold d a e u filterCost; ring)
  refine ⟨h0.trans ((le_add_of_nonneg_right hd).trans ((le_add_of_nonneg_right hh).trans hf)),
    fun r => le_trans ?_ hf⟩
  by_cases hr : 8*s ≤ r+1
  · apply le_add_of_nonneg_of_le (add_nonneg ha hd)
    apply (mul_le_mul_of_nonneg_right (he r hr p) (by positivity : 0 ≤ ((r:ℝ)+1)^p)).trans_eq
    unfold early late e u
    have hr' : 0 < (r:ℝ)+1 := by positivity
    field_simp
  apply le_trans _ (le_add_of_nonneg_right hh)
  apply le_add_of_nonneg_of_le ha
  have hx : (r:ℝ)+1 ≤ 8*(s:ℝ)+1 := by exact_mod_cast (show r+1 ≤ 8*s+1 by omega)
  exact mul_le_mul ((loss_le _ _ _).trans (mul_le_mul_of_nonneg_left h0 (by norm_num)))
    (pow_le_pow_left₀ (by positivity) hx p) (by positivity) (by positivity : 0 ≤ 2*a)

theorem Piece.channel (ha : A.IsHermitian) (hv : Speed A 1 v) (ht : Diagonalizes A F)
    (hg : 0 < g) (h : Piece i s V b) :
    Profile i (channel A F g V) (fun p => filterCost v g s 0 p * b) := by
  apply filter_profile hv.nonneg hg 0 h.size
  · simpa only [pow_zero,mul_one] using channel_le ha ht hg V
  intro r hr p
  simpa only [pow_zero,mul_one,add_zero] using
    channel_map ha ht hg V (loss i r) (dynamic_loss ha hv h.loc hr p)

theorem Piece.generator (ha : A.IsHermitian) (hv : Speed A 1 v) (ht : Diagonalizes A F)
    (hg : 0 < g) (h : Piece i s V b) :
    Profile i (generator A F g V) (fun p => filterCost v g s 1 p * b) := by
  apply filter_profile hv.nonneg hg 1 h.size
  · exact (generator_le ha ht hg V).trans_eq (by rw [timeScale,pow_one]; ring)
  intro r hr p
  rw [pow_one]
  exact generator_map ha ht hg V (loss i r) (late_nn _ _ hv.nonneg (norm_nonneg _))
    (dynamic_loss ha hv h.loc hr p)

end Propagation
end Kitaev
