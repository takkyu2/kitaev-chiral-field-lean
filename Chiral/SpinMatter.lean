module

public import Chiral.Skew
public import Chiral.Legs
public import Chiral.Arms

/-!
# Exact physical spin representation of the chiral Majorana Hamiltonian
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana

variable {L : ℕ} [NeZero L]

def hop (g : Gauge L) (a : Axis) :=
  Matter.link (![shift L false g,shift L true g,(1 : Op (Cell L))] a)

theorem hop_skew (g : Gauge L) (a : Axis) :
    (hop g a)ᵀ = -hop g a := by
  apply Matter.skew_link
  fin_cases a
  · exact shift_real false g
  · exact shift_real true g
  simp

theorem hop_joint (g : Gauge L) (a : Axis) :
    form leg (hop g a) * sector g = stripe L a * sector g := by
  have ha (b : Bool) :
      form leg (hop g (axis b)) * sector g = stripe L (axis b) * sector g := by
    have he := form_shift b g
    simp_rw [edge_bond] at he
    cases b <;> exact he
  fin_cases a
  · exact ha false
  · exact ha true
  change form leg (Matter.link (1:Op (Cell L))) * sector g = stripe L 2 * sector g
  rw [form_one]
  have he (r : Cell L) : pair (bond L r 2) 2 = az r := by
    change sa r 2 * sb (r+0) 2 = _
    rw [add_zero]; rfl
  simp only [stripe,he]

theorem mul_joint (g : Gauge L) (a b : Axis) :
    form leg (hop g a) * form leg (hop g b) * sector g =
    stripe L a * stripe L b * sector g := by
  rw [mul_assoc,(form_sector _ _).eq,← mul_assoc,hop_joint,mul_assoc,
    ← (form_sector _ _).eq,hop_joint,mul_assoc]

theorem comm_joint (hL : 2 ≤ L) (g : Gauge L) (a : Axis) :
    form leg (hop g a * hop g (a+1) - hop g (a+1) * hop g a) * sector g =
    Complex.I • turnSum L a * sector g := by
  apply smul_right_injective (Obs L) (by norm_num : (2:ℂ) ≠ 0)
  dsimp only
  rw [← Matrix.smul_mul,← (legs L).lie _ (hop_skew _ _),sub_mul,mul_joint,mul_joint,
    ← sub_mul,stripe_diff hL,← Matrix.smul_mul,smul_smul]

theorem mass_joint (hL : 2 ≤ L) (g : Gauge L) :
    form leg (Matter.massOp (shift L false g) (shift L true g)) * sector g =
    -chirality L * sector g := by
  rw [Matter.massOp,Matter.current_bracket (Matter.link_star _) (Matter.link_star _)
    (Matter.link_star _)]
  let A (a : Axis) := hop g a * hop g (a+1) - hop g (a+1) * hop g a
  change form leg (Complex.I • (A 0 + A 1 + A 2)) * sector g = _
  simp only [A,map_smul,map_add,Matrix.smul_mul,add_mul,comm_joint hL,
    ← smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,chirality_turn,neg_mul]

theorem spin_stripes (K : Triple) (κ : ℝ) :
    spinH K 0 0 κ L = K 2 • stripe L 2 + K 0 • stripe L 0 + K 1 • stripe L 1 -
      κ • chirality L := by
  simp only [spinH,H,Complex.ofReal_zero,Pi.zero_apply,zero_smul,Finset.sum_const_zero,
    sub_zero,add_zero,Complex.coe_smul]
  rw [Finset.sum_comm,Fin.sum_univ_three]
  simp only [stripe,smul_neg,Finset.smul_sum]
  abel

def matrix (g : Gauge L) (x y κ : ℝ) :=
  Matter.generator x y κ (shift L false g) (shift L true g)

theorem form_exact (hL : 2 ≤ L) (g : Gauge L) (x y κ : ℝ) :
    form leg (matrix g x y κ) * sector g = exactH L x y κ * sector g := by
  rw [matrix,Matter.generator,Matter.kinetic]
  change form leg (hop g 2 + x • hop g 0 + y • hop g 1 +
    κ • Matter.massOp (shift L false g) (shift L true g)) * sector g = _
  rw [exactH,spin_stripes]
  change _ = ((1:ℝ) • stripe L 2 + x • stripe L 0 + y • stripe L 1 - κ • chirality L) * sector g
  simp only [map_add,form_real,add_mul,Matrix.smul_mul,hop_joint,mass_joint hL,neg_mul,
    smul_neg,one_smul,sub_eq_add_neg]

theorem scale_exact (K : Triple) (hk : 0 < K 2) (κ : ℝ) :
    spinH K 0 0 κ L = K 2 • exactH L (K 0/K 2) (K 1/K 2) (κ/K 2) := by
  rw [exactH,spin_stripes,spin_stripes]
  change _ = K 2 • ((1:ℝ) • stripe L 2 + (K 0/K 2) • stripe L 0 +
    (K 1/K 2) • stripe L 1 - (κ/K 2) • chirality L)
  rw [one_smul,smul_sub,smul_add,smul_add,smul_smul,smul_smul,smul_smul,
    mul_div_cancel₀ _ hk.ne',mul_div_cancel₀ _ hk.ne',mul_div_cancel₀ _ hk.ne']

theorem dimer_polar :
    form leg ((2:ℝ)⁻¹ • (1 + Matter.link (1:Op (Cell L)))) = Q L := by
  have hh := (legs L).sym (A := 1) (by simp)
  have hv : form leg (1:Op (Pin L)) = ∑ _i : Cell L, (1:Obs L) := by
    rw [hh,trace_one]
    rw [show Fintype.card (Pin L) = Fintype.card (Cell L) + Fintype.card (Cell L)
      from Fintype.card_sum, Nat.cast_add,add_smul,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),Finset.sum_const,Finset.card_univ]
    exact Nat.cast_smul_eq_nsmul ℂ _ _
  rw [form_real,map_add,hv,form_one,← sub_eq_add_neg,← Finset.sum_sub_distrib,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← double_reject,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

end Paths
end Kitaev
