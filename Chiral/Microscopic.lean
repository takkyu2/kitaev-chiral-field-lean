module

public import Chiral.Parity

/-!
# Microscopic chiral Hamiltonian and the four face color classes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem nbr_ne (i : Site L) (a : Axis) : nbr i a ≠ i := by
  obtain ⟨r,b⟩ := i
  cases b <;> simp [nbr]

omit [NeZero L] in
theorem nbr_inj (hL : 2 ≤ L) (i : Site L) : Function.Injective (nbr i) := by
  let _ : Fact (1 < L) := ⟨hL⟩
  obtain ⟨r,b⟩ := i
  intro a c h
  have he : offset L a = offset L c := by
    cases b <;> simpa [nbr] using h
  fin_cases a <;> fin_cases c <;> simp_all [offset, Axis]

/-- Bond written with either endpoint as its center. -/
def arm (i : Site L) (a : Axis) := σ i a * σ (nbr i a) a

theorem arm_reflect (i : Site L) (a : Axis) : Reflection (arm i a) :=
  (σ_reflection i a).mul (σ_reflection _ _) (σ_commute (nbr_ne _ _).symm _ _)

theorem arm_W (i : Site L) (a : Axis) (s : Cell L) : Commute (arm i a) (W s) := by
  rcases i with ⟨r,b⟩
  cases b
  · exact bond_W r s a
  rw [arm, (σ_commute (nbr_ne _ _).symm a a).eq]
  have he := bond_W (r - offset L a) s a
  change Commute (sa (r-offset L a) a * sb (r-offset L a+offset L a) a) (W s) at he
  rw [sub_add_cancel] at he
  exact he

theorem arm_product (i : Site L) (a : Axis) :
    arm i a * arm i (a+1) = Complex.I • tripleSpin i a := by
  rw [arm,arm,(σ_commute (nbr_ne _ _).symm a a).eq,
      ← mul_assoc, mul_assoc _ (σ i a) (σ i (a+1)), σ_cyclic, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem triple_arms (i : Site L) (a : Axis) :
    tripleSpin i a = (-Complex.I) • (arm i a * arm i (a+1)) := by
  rw [arm_product,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem triple_W (i : Site L) (a : Axis) (s : Cell L) :
    Commute (tripleSpin i a) (W s) := by
  rw [triple_arms]
  exact ((arm_W i a s).mul_left (arm_W i (a+1) s)).smul_left _

theorem triple_reflect (hL : 2 ≤ L) (i : Site L) (a : Axis) :
    Reflection (tripleSpin i a) := by
  have hn := (nbr_inj hL i).ne (show a ≠ a+1 by fin_cases a <;> decide)
  exact ((σ_reflection _ _).mul (σ_reflection _ _) (σ_commute (nbr_ne i a) _ _)).mul
    (σ_reflection _ _) ((σ_commute hn _ _).mul_left (σ_commute (nbr_ne _ _).symm _ _))

theorem chirality_W (L : ℕ) [NeZero L] (s : Cell L) : Commute (chirality L) (W s) :=
  Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun a _ => triple_W i a s))

theorem chirality_hermitian (hL : 2 ≤ L) : (chirality L).IsHermitian := by
  have ht (i : Site L) (a : Axis) := (triple_reflect hL i a).herm.eq
  simp only [chirality, IsHermitian, conjTranspose_sum, ht]

theorem spinH_hermitian (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    (spinH K J h κ L).IsHermitian :=
  (H_hermitian L K J h).sub ((chirality_hermitian hL).smul (by simp [IsSelfAdjoint]))

theorem spinH_flux_iff (hL : 2 ≤ L) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (s : Cell L) :
    Commute (spinH K J h κ L) (W s) ↔ J = 0 ∧ h = 0 := by
  rw [spinH, ← flux_iff hL K J h s]
  have ht := (chirality_W L s).smul_left (κ : ℂ)
  exact ⟨fun hc => by simpa only [sub_add_cancel] using hc.add_left ht,
    fun hc => hc.sub_left ht⟩

theorem hex_eq (hL : 2 ≤ L) (r : Cell L) : hexagon r = W r :=
  (W_hexagon hL r).symm

theorem zeroFlux_eq (hL : 2 ≤ L) : zeroFlux L = flat L := by
  simp_rw [zeroFlux, hex_eq hL]
  rfl

/-! ## Products of faces

For a mask m, a field insertion is charged by the difference of m at the
two neighboring plaquettes. Linear masks suffice for the three field
components. The product mask detects every wrong-color exchange. -/

def mask (m : Cell L → Bit) : Obs L :=
  word (cells L) fun s => if m s = 1 then W s else 1

theorem mask_flat (m : Cell L → Bit) : mask m * flat L = flat L := by
  apply word_fixed
  intro s _
  split
  · exact (flux_checks L).fixed (mem_cells s)
  · exact one_mul _

theorem mask_W (m : Cell L → Bit) (r : Cell L) : Commute (W r) (mask m) := by
  apply word_commute
  intro s _
  split
  · exact W_W _ _
  · exact Commute.one_right _

theorem flat_mask (m : Cell L → Bit) : flat L * mask m = flat L :=
  (vacuum_commute (fun s _ => (mask_W m s).symm)).symm.eq.trans (mask_flat m)

theorem mask_kill {m : Cell L → Bit} {A : Obs L} (ha : Cross A (mask m) 1) :
    flat L * A * flat L = 0 := by
  have he := congrArg (fun T => flat L * T * flat L) (cross_one.mp ha)
  rw [mul_assoc _ (A * _), mul_assoc A, mask_flat, mul_neg, neg_mul, ← mul_assoc (flat L) (mask m),
    flat_mask, ← mul_assoc] at he
  exact neg_matrix_eq_self he.symm

theorem mask_comm {A : Obs L} (ha : ∀ s, Commute A (W s)) (m : Cell L → Bit) :
    Commute A (mask m) := by
  apply word_commute
  intro s _
  split
  · exact ha s
  · exact Commute.one_right _

theorem cross_mask_sum {A : Obs L} (m f : Cell L → Bit) (ha : ∀ s, Cross A (W s) (f s)) :
    Cross A (mask m) (∑ s, m s * f s) := by
  have ht : ∀ s ∈ cells L, Cross A (if m s = 1 then W s else 1) (m s * f s) := by
    intro s _
    have h : m s = 0 ∨ m s = 1 := by generalize m s = b; revert b; decide
    rcases h with h|h
    · simp [h]
    · simpa [h] using ha s
  have hh := cross_word (f := fun s => if m s = 1 then W s else 1) (cells L)
    (fun s => m s * f s) ht
  unfold cells at hh
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset] at hh
  exact hh

theorem mask_pair {A : Obs L} (m : Cell L → Bit) (r p q : Cell L)
    (ha : ∀ s, Cross A (W s) (δ r (s+p)+δ r (s+q))) :
    Cross A (mask m) (m (r-p) + m (r-q)) := by
  have hd (u : Cell L) : (∑ s, m s * δ r (s+u)) = m (r-u) := by
    simp [δ, ← sub_eq_iff_eq_add]
  have hh := cross_mask_sum m _ ha
  simp only [mul_add, Finset.sum_add_distrib, hd] at hh
  exact hh

def cx (hl : Even L) (s : Cell L) := ZMod.castHom hl.two_dvd Bit s.1
def cy (hl : Even L) (s : Cell L) := ZMod.castHom hl.two_dvd Bit s.2

def linearMask (hl : Even L) (a : Axis) (s : Cell L) : Bit :=
  ![cx hl s,cy hl s,cx hl s + cy hl s] a

def quadMask (hl : Even L) (s : Cell L) : Bit := cx hl s * cy hl s

def endpoints (L : ℕ) (s : Bool) (a : Axis) : Cell L × Cell L :=
  if s then ![(ex,diagStep),(ey,diagStep),(ex,ey)] a
  else ![(0,ey),(0,ex),(ex,ey)] a

def charge (m : Cell L → Bit) (i : Site L) (a : Axis) : Bit :=
  m (i.1 - (endpoints L i.2 a).1) + m (i.1 - (endpoints L i.2 a).2)

theorem spin_mask (m : Cell L → Bit) (i : Site L) (a : Axis) :
    Cross (σ i a) (mask m) (charge m i a) := by
  rcases i with ⟨r,s⟩
  cases s <;> fin_cases a
  · exact mask_pair m r 0 ey (by simpa [sa] using sa_x_W r)
  · exact mask_pair m r 0 ex (by simpa [sa] using sa_y_W r)
  · exact mask_pair m r ex ey (tz_W r)
  · exact mask_pair m r ex diagStep (ax_W r)
  · exact mask_pair m r ey diagStep (sb_y_W r)
  · exact mask_pair m r ex ey (sb_z_W r)

omit [NeZero L] in
theorem linear_charge (hl : Even L) (i : Site L) (a b : Axis) :
    charge (linearMask hl b) i a = (if a = b then 0 else 1) := by
  rcases i with ⟨r,s⟩
  cases s <;> fin_cases a <;> fin_cases b <;>
    simp [charge, endpoints, linearMask, cx, cy, diagStep, ex, ey, -ZMod.castHom_apply,
      sub_eq_add_neg, add_comm, add_left_comm]

/-- A field in direction a commutes with the a rotation and anticommutes with both others. -/
theorem field_cross (hl : Even L) (i : Site L) (a b : Axis) :
    Cross (σ i a) (mask (linearMask hl b)) (if a = b then 0 else 1) :=
  linear_charge hl i a b ▸ spin_mask (linearMask hl b) i a

omit [NeZero L] in
theorem quad_charge (hl : Even L) (r : Cell L) (a b : Axis) :
    charge (quadMask hl) (r,false) b + charge (quadMask hl) (r + offset L a,true) b =
      (if a = b then 0 else 1) := by
  fin_cases a <;> fin_cases b <;>
    simp [charge, endpoints, quadMask, offset, cx, cy, diagStep, ex, ey,
      -ZMod.castHom_apply, sub_eq_add_neg] <;>
    generalize (ZMod.castHom hl.two_dvd Bit) r.1 = x <;>
    generalize (ZMod.castHom hl.two_dvd Bit) r.2 = y <;> decide +revert

theorem exchange_cross (hl : Even L) (r : Cell L) (a b : Axis) :
    Cross (pair (bond L r a) b) (mask (quadMask hl)) (if a = b then 0 else 1) := by
  rw [← quad_charge hl r a b]
  exact (spin_mask (quadMask hl) (r,false) b).mul_left
    (spin_mask (quadMask hl) (r+offset L a,true) b)

end Kitaev
