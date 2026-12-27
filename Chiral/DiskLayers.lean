module

public import Chiral.PlaneDisk

/-!
# Integrating a truncated reciprocal energy using the two-cone count
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}


open Grid
variable {v : Cell L → ℝ}

def avg (v : Cell L → ℝ) := ((L:ℝ)^2)⁻¹ * ∑ i, v i

theorem avg_mono {f h : Cell L → ℝ} (he : ∀ i, f i ≤ h i) : avg f ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => he i) (by positivity)

theorem avg_add {f h : Cell L → ℝ} : avg (fun i => f i+h i) = avg f + avg h := by
  rw [avg,avg,avg,Finset.sum_add_distrib,mul_add]

theorem avg_scale {f : Cell L → ℝ} (c : ℝ) : avg (fun i => c * f i) = c * avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_left_comm]

theorem avg_const (c : ℝ) : avg (fun _ : Cell L => c) = c := by
  have hl := NeZero.pos L
  simp only [avg,Finset.sum_const,Finset.card_univ,Cell,Fintype.card_prod,ZMod.card,
    nsmul_eq_mul,Nat.cast_mul]
  field_simp

theorem disk_drop (hu : 0 < u) (hd : 0 ≤ d) (hv : 0 ≤ a) (hc : b*a ≤ d) :
    disk u b * a ≤ disk (u/2) b * a + (d/u)*disk u b := by
  unfold disk
  split
  next hh =>
    split
    · rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    next hb =>
      rw [zero_mul,zero_add,one_mul,mul_one,le_div_iff₀ hu]
      nlinarith
  rw [zero_mul,mul_zero,add_zero]
  split <;> simp [hv]

def restrictDisk (g : Gauge L) (x y κ : ℝ) (v : Cell L → ℝ) (u : ℝ) :=
  avg (fun i => disk u (bandHalf g x y κ i) * v i)

theorem layers (hx : Near x) (hy : Near y) (hd : 0 ≤ d)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 2 ∧ bandHalf g x y κ i * v i ≤ d)
    (m : ℕ) (hu : 0 < u) (hw : u ≤ 1) (hL : 1 ≤ L*(u*(1/2:ℝ)^m)) :
    restrictDisk g x y κ v u ≤ 8*10^12*(d*u + (u*(1/2:ℝ)^m)^2) := by
  have hl : 1 ≤ L*u := hL.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hu.le (pow_le_one₀ (by norm_num) (by norm_num))) (by positivity))
  have hs : avg (fun i => disk u (bandHalf g x y κ i)) ≤ 4*10^12*u^2 :=
    disk_density hx hy hu hw hl g κ
  induction m generalizing u with
  | zero =>
    rw [restrictDisk]
    have he (i) : disk u (bandHalf g x y κ i) * v i ≤ 2 * disk u (bandHalf g x y κ i) := by
      unfold disk; split <;> simp [(hv i).2.1]
    apply (avg_mono he).trans
    rw [avg_scale,pow_zero,mul_one]
    linarith only [hs,mul_nonneg hd hu.le]
  | succ m ih =>
    have ht : u/2*(1/2:ℝ)^m = u*(1/2:ℝ)^(m+1) := by rw [pow_succ]; ring
    have hu' : 0 < u/2 := by positivity
    have hw' : u/2 ≤ 1 := by linarith
    have hL' : 1 ≤ L*(u/2) := by
      rw [← ht] at hL
      exact hL.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu'.le
        (pow_le_one₀ (by norm_num) (by norm_num))) (by positivity))
    have hh := ih hu' hw' (by rw [ht]; exact hL) hL' (disk_density hx hy hu' hw' hL' g κ)
    rw [ht,restrictDisk] at hh
    apply (avg_mono (fun i => disk_drop hu hd (hv i).1 (hv i).2.2)).trans
    rw [avg_add,avg_scale]
    apply (add_le_add hh (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ d/u))).trans_eq
    field_simp
    ring

theorem harmonic_bound (hx : Near x) (hy : Near y) (hd : 0 ≤ d)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 2 ∧ bandHalf g x y κ i * v i ≤ d)
    (hm : ((1/2:ℝ)^m)^2 ≤ d) (hL : 2^m ≤ L) : avg v ≤ 2*10^13*d := by
  have hs : 1 ≤ L*((1:ℝ)*(1/2:ℝ)^m) := by
    rw [one_mul,div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hL
  have hh := layers hx hy hd hv m zero_lt_one le_rfl hs
  rw [restrictDisk,one_mul,mul_one] at hh
  have hh' (i) : v i ≤ disk 1 (bandHalf g x y κ i)*v i+d := by
    unfold disk
    split
    · rw [one_mul]; exact le_add_of_nonneg_right hd
    next hn =>
      rw [zero_mul,zero_add]
      exact (le_mul_of_one_le_left (hv i).1 (by linarith)).trans (hv i).2.2
  apply (avg_mono hh').trans
  rw [avg_add,avg_const]
  linarith

theorem mesh (hd : 0 < d) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (g : Gauge L) (x y κ : ℝ), Near x → Near y →
    ∀ v : Cell L → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 2 ∧ bandHalf g x y κ i * v i ≤ d) →
      avg v ≤ 2*10^13*d := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := ((ht.pow 2).eventually (gt_mem_nhds (by simpa using hd : (0:ℝ)^2 < d))).exists
  filter_upwards [eventually_ge_atTop (2^m)] with L hL
  intro inst g x y κ hx hy v hv
  exact harmonic_bound hx hy hd.le hv (le_of_lt hm) hL

end PlaneSpin
end Kitaev
