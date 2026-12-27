module

public import Chiral.LightCone
public import Chiral.SpinLayer

/-!
# Lieb–Robinson estimate for the full spin Hamiltonian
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
variable {μ v : ℝ}

theorem local_cone (ha : A.IsHermitian) (hs : Speed A μ v) (hμ : 0 ≤ μ)
    (hV : Local i s V) (hB : Local k r B) (t : ℝ) :
    ‖bracket B (evolve A t V)‖ ≤
      32 * ((r:ℝ)+1)^2 * ‖B‖ * ‖V‖ * exp (μ*(s+r) + v*|t| - μ*separation i k) := by
  apply (localized hB _).trans
  let D := exp (μ * ((s:ℝ)+r) + v*|t| - μ*separation i k)
  have hh (j) (hj : j ∈ region k.1 r) :
      ‖bracket (gen j) (evolve A t V)‖ ≤ 2 * ‖V‖ * D := by
    apply (cone ha hs hμ hV t j).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : (separation i k:ℝ) ≤ rad i.1 j.1.1 + (r:ℝ) := by
      have h1 := rad_triangle i.1 j.1.1 k.1
      rw [rad_symm j.1.1 k.1] at h1
      exact_mod_cast h1.trans (Nat.add_le_add_left (region_mem.mp hj) _)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left he hμ]
  have hb : ((region k.1 r).card:ℝ) ≤ 16*((r:ℝ)+1)^2 := by exact_mod_cast region_card k.1 r
  have hg := Finset.sum_le_card_nsmul _ _ _ hh
  rw [nsmul_eq_mul] at hg
  have hd : 0 ≤ D := (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left
    (hg.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (norm_nonneg B)).trans_eq
  unfold D
  ring

def velocity (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :=
  cost 1 (strength K J h κ) (exp 2)

theorem spin_speed (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    Speed (spinH K J h κ L) 1 (velocity K J h κ) := by
  simpa only [velocity,Nat.cast_one,mul_one,one_mul] using
    (spin_layer L K J h κ).speed (μ := 1) zero_le_one

theorem spin_cone (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ)
    (hV : Local i s V) (hB : Local k r B) (t : ℝ) :
    ‖bracket B (evolve (spinH K J h κ L) t V)‖ ≤
      32 * ((r:ℝ)+1)^2 * ‖B‖ * ‖V‖ *
        exp (s + (r:ℝ) + velocity K J h κ * |t| - separation i k) := by
  simpa only [one_mul] using local_cone (spinH_hermitian hL K J h κ)
    (spin_speed _ _ _ _) zero_le_one hV hB t

end Propagation
end Kitaev
